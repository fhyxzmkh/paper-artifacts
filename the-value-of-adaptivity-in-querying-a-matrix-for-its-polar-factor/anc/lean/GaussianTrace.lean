import GaussianEntries
open Matrix MeasureTheory Real Finset Filter Topology
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Sq" => (J → J → ℝ)
local notation "Mat" => Matrix J J ℝ
variable {t : ℝ}

def rsum (t : ℝ) (x : Sq) := t * (res t (Matrix.of x)).trace
def stieltjes (n : ℕ) (t : ℝ) := (∫ x, rsum t x ∂ensemble n) / dim n

lemma sum_r (t : ℝ) (x : Sq) : ∑ j, axR t j x = rsum t x := by
  simp [axR,rsum,Matrix.trace,mul_sum]
lemma sum_l (ht : 0 < t) (x : Sq) : ∑ i, axL t i x = rsum t x := by
  unfold axL
  rw [← mul_sum]
  change t * (res t (Matrix.of x)ᵀ).trace = _
  rw [res_trace ht]; rfl

lemma rs_int (ht : 0 < t) (n : ℕ) : Integrable (rsum t) (ensemble n) := by
  simp_rw [show (rsum t : (Fin (n+1) → Fin (n+1) → ℝ) → ℝ) = fun x => ∑ j, axR t j x from
    funext fun x => (sum_r t x).symm]
  exact integrable_finsetSum _ fun j _ =>
    bounded_int _ (cr ht j).measurable (fun x => scaled_bound ht (Matrix.of x) j)

lemma rs_mean (ht : 0 < t) (n : ℕ) :
    0 ≤ stieltjes n t := by
  apply div_nonneg _ (dim_pos n).le
  apply integral_nonneg
  intro x
  rw [← sum_r]
  exact sum_nonneg fun j _ => mul_nonneg ht.le (diag_res ht (Matrix.of x) j).1

lemma sum_ev {f : J → J → Sq → ℝ} (h : ∀ i j, Integrable (f i j) (ensemble n)) :
    (∑ i, ∑ j, ∫ x, f i j x ∂ensemble n) =
      ∫ x, ∑ i, ∑ j, f i j x ∂ensemble n := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  simp_rw [show ∀ i, (∫ x, ∑ j, f i j x ∂ensemble n) = ∑ j, ∫ x, f i j x ∂ensemble n from
    fun i => integral_finsetSum _ (fun j _ => h i j)]

lemma rs_var (ht : 0 < t) (n : ℕ) :
    ((∫ x, (rsum t x)^2 ∂ensemble n) - (dim n * stieltjes n t)^2)
      ∈ Set.Icc (0:ℝ) ((1/t)^2 * dim n) := by
  rw [stieltjes,mul_div_cancel₀ _ (dim_pos n).ne']
  constructor
  · let m := ∫ x, rsum t x ∂ensemble n
    have b : Integrable (fun x => (rsum t x)^2) (ensemble n) := by
      have eq (x : Fin (n+1) → Fin (n+1) → ℝ) : rsum t x ^ 2 =
          ∑ i, ∑ j, axL t i x * axR t j x := by
        simp only [← mul_sum,← sum_mul,sum_r,sum_l ht,sq]
      simp_rw [eq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int_pair ht i j
    have hi := (rs_int ht n).const_mul (2*m)
    have h := integral_mono (hi.sub (integrable_const (m^2))) b
      (fun x => show 2*m*rsum t x-m^2 ≤ rsum t x^2 from by nlinarith [sq_nonneg (rsum t x-m)])
    simp only [Pi.sub_apply] at h
    rw [integral_sub hi (integrable_const _),integral_const_mul] at h
    simp only [integral_const,probReal_univ,one_smul] at h
    unfold m at h
    linarith only [h]
  · have h := inverse_trace_variance (rowLaw n) ht
      (fun x : Fin (n+1) → Fin (n+1) → ℝ => res t (Matrix.of x))
      (fun x => right_res ht _) (fun x => left_res ht _)
      (continuous_const.mul (((diff_res ht).continuous.comp (mat_cont n)).matrix_trace)).measurable
    simpa only [dim,rsum,Nat.cast_succ,mul_comm] using h

theorem gaussian_trace_data (ht : 0 < t) (n : ℕ) :
    Nonempty (TraceData n t (stieltjes n t) ((1/t)^2)) := by
  refine ⟨{ Ω := Fin (n+1) → Fin (n+1) → ℝ
            μ := ensemble n
            A := axL t
            B := axR t
            C := fun i j => ∫ x : Fin (n+1) → Fin (n+1) → ℝ, x i j * fj t i j x ∂ensemble n
            D := fun i j => ∫ x, (fj t i j x)^2 ∂ensemble n
            same := fun x => (sum_l ht x).trans (sum_r t x).symm
            int := int_pair ht
            parts := matrix_parts ht
            trace := ?_
            correction := ?_
            fluctuation := ?_ }⟩
  · rw [sum_ev (int_gf ht)]
    have he (x : Fin (n+1) → Fin (n+1) → ℝ) :
        (∑ i, ∑ j, x i j * fj t i j x) = dim n - t * rsum t x := by
      have h := trace_balance (t:=t) (X:=Matrix.of x) (B:=res t (Matrix.of x)) (right_res ht _)
      simpa [fj,flux,dim,rsum,sq,mul_assoc] using h
    simp_rw [he]
    rw [integral_sub (integrable_const _) ((rs_int ht n).const_mul t),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul,stieltjes]
    change dim n - _ = dim n * _
    have pos := dim_pos n
    field_simp
  · rw [sum_ev (int_sqF ht)]
    refine ⟨integral_nonneg (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),?_⟩
    have hi := integrable_finsetSum univ fun i _ =>
      integrable_finsetSum univ fun j _ => int_sqF (n:=n) ht i j
    have hl := integral_mono hi (integrable_const ((1/t)^2 * dim n)) (fun x => by
      refine (correction_bound ht (right_res ht (Matrix.of x)) (sym_res ht _)).trans ?_
      simp only [Fintype.card_fin,Nat.cast_succ,dim]
      field_simp
      linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    simpa [dim] using hl
  · simp_rw [sum_l ht]
    exact rs_var ht n

theorem gaussian_axis_limit (ht : 0 < t) :
    Tendsto (fun n => stieltjes n t) atTop (𝓝 (mpRoot t)) := by
  apply dyson_limit ht _ (rs_mean ht)
  have htop : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => (1/t)^2/dim n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards with n
  obtain ⟨V,W,hv,bv,hw,bw,eq⟩ := trace_defect (gaussian_trace_data ht n).some
  rw [sub_zero,Real.norm_eq_abs,abs_le]
  unfold dim
  constructor <;> linarith

end
end Polar

#print axioms Polar.sum_r
#print axioms Polar.sum_l
#print axioms Polar.rs_int
#print axioms Polar.rs_mean
#print axioms Polar.sum_ev
#print axioms Polar.rs_var
#print axioms Polar.gaussian_trace_data
#print axioms Polar.gaussian_axis_limit
