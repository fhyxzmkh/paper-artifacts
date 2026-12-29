import PlaneMix
import Typical
open Matrix Real MeasureTheory Finset Filter Topology
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
variable {t : ℝ}

def matH (t : ℝ) (x : Input n) := t^2 • res t (Matrix.of x)ᵀ

lemma hsq_int (ht : 0 < t) (i j : J) :
    Integrable (fun x : Input n => (matH t x i j)^2) (ensemble n) := by
  have h : Continuous (fun x : Input n => matH t x i j) :=
    ((continuous_const (y:=t^2)).smul ((diff_res ht).continuous.comp (mat_cont n).matrix_transpose)).matrix_elem i j
  refine bounded_sq _ h.measurable (M:=‖t^2‖ * √((1/t^2)/t^2)) ?_
  intro x
  rw [matH,Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (res_bound ht _ _ _) (norm_nonneg _)

lemma pair_second (ht : 0 < t) (i j : J) :
    (∫ x, (matH t x i i - matH t x j j)^2 ∂ensemble n) ≤
    4*(∫ x, matH t x i j ^ 2 ∂ensemble n) := by
  by_cases hij : i=j
  · subst j
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  let U := mix i j
  have hu : U * Uᵀ = 1 := mix_orth hij
  have hspin := spin_preserves U 1 hu (by simp)
  have eq (x : Input n) : matH t x i i - matH t x j j = 2*matH t (spin U 1 x) i j := by
    have hs : (matH t x)ᵀ = matH t x := by rw [matH,transpose_smul,sym_res ht]
    rw [← mix_entry hij _ hs]
    have em : Matrix.of (spin U 1 x) = U * Matrix.of x := by
      change U * Matrix.of x * (1:Mat)ᵀ = _
      rw [transpose_one,Matrix.mul_one]
    rw [matH,matH,em,transpose_mul,rotate_res ht _ _ hu,Matrix.mul_smul,Matrix.smul_mul]
  simp_rw [eq,mul_pow,show (2:ℝ)^2=4 by norm_num]
  rw [integral_const_mul]
  have hm := (hsq_int ht i j).aestronglyMeasurable
  rw [← hspin.map_eq] at hm
  have e := integral_map hspin.measurable.aemeasurable hm
  rw [hspin.map_eq] at e
  exact le_of_eq (congrArg (fun a : ℝ => 4*a) e.symm)

lemma h_mass (ht : 0 < t) (x : Input n) (j : J) :
    (∑ i, (matH t x i j)^2) ≤ 1 := by
  let X := (Matrix.of x)ᵀ
  let B := res t X
  have eq : Xᵀ * X * B = 1 - t^2 • B := by
    have h := right_res ht X
    unfold reg at h
    rw [add_mul,Matrix.smul_mul,Matrix.one_mul,add_comm (t^2 • res t X)] at h
    exact eq_sub_of_add_eq h
  have h : (X*B)ᵀ*(X*B) = B - t^2 • (Bᵀ*B) := by
    rw [transpose_mul,show Bᵀ=B from sym_res ht X,← Matrix.mul_assoc,Matrix.mul_assoc B Xᵀ X,
        Matrix.mul_assoc,eq,mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have h0 : 0 ≤ ((X*B)ᵀ*(X*B)) j j := by
    simp only [Matrix.mul_apply,transpose_apply,← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h] at h0
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,← sq] at h0
  have e := (sub_nonneg.mp h0).trans (diag_res ht X j).2
  simp only [matH,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [le_div_iff₀ (by positivity)] at e
  change (t^2)^2 * (∑ i, (B i j)^2) ≤ _
  linarith only [e]

def pairMass (t : ℝ) (x : Input n) :=
  ∑ i, ∑ j, (matH t x i i - matH t x j j)^2

lemma pair_int (ht : 0 < t) (i j : J) :
    Integrable (fun x : Input n => (matH t x i i - matH t x j j)^2) (ensemble n) := by
  have e (k : J) (x : Input n) : matH t x k k = t * axL t k x := by
    simp [matH,axL,sq,mul_assoc]
  have d (k : J) : MemLp (fun x => matH t x k k) 2 (ensemble n) := by
    apply (memLp_two_iff_integrable_sq _).mpr (hsq_int ht k k)
    simp_rw [e]
    exact (continuous_const.mul (cl ht k)).aestronglyMeasurable
  have hm := (d i).sub (d j)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

theorem pair_total (ht : 0 < t) (n : ℕ) :
    Integrable (pairMass t) (ensemble n) ∧
    (∫ x, pairMass t x ∂ensemble n) ≤ 4 * dim n := by
  have hi := integrable_finsetSum univ fun i _ =>
    integrable_finsetSum univ fun j _ => hsq_int (n:=n) ht i j
  refine ⟨integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => pair_int ht i j,?_⟩
  have hm (x : Input n) : (∑ i, ∑ j, (matH t x i j)^2) ≤ dim n := by
    rw [Finset.sum_comm]
    simpa [dim] using Finset.sum_le_sum (s:=univ) (fun j _ => h_mass ht x j)
  have le := integral_mono hi (integrable_const (dim n)) hm
  simp only [integral_const,probReal_univ,one_smul] at le
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 4))
  unfold pairMass
  rw [← sum_ev (pair_int ht),← sum_ev (hsq_int ht), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => pair_second ht i j

lemma diag_variation (v : J → ℝ) (c : ℝ) :
    (∑ i, |v i-c|)^2 ≤
      (∑ i, ∑ j, (v i-v j)^2)/2 + ((∑ i, v i) - dim n*c)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun i => |v i-c|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,Nat.cast_succ,nsmul_eq_mul,
    mul_one,sq_abs] at h
  apply h.trans
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul, sum_const, card_univ,Fintype.card_fin,
    Nat.cast_succ,nsmul_eq_mul,dim]
  apply le_of_eq
  ring

def diagDev (t c : ℝ) (x : Input n) := ∑ i, |matH t x i i-c|

lemma dev_int (ht : 0 < t) (c : ℝ) (n : ℕ) :
    Integrable (diagDev t c) (ensemble n) := by
  apply integrable_finsetSum
  intro i _
  have hi := bounded_int (ensemble n) (cl ht i).measurable
    (fun x => scaled_bound ht (Matrix.of x)ᵀ i)
  have hh : (fun x : Input n => matH t x i i) = fun x => t * axL t i x := by
    ext x; simp [matH,axL,sq,mul_assoc]
  have h0 : Integrable (fun x : Input n => matH t x i i) (ensemble n) := by
    rw [hh]; exact hi.const_mul _
  exact (h0.sub (integrable_const c)).abs

theorem dev_center (ht : 0 < t) (n : ℕ) :
    (∫ x, diagDev t (t*stieltjes n t) x ∂ensemble n) ≤ √(3*dim n) := by
  obtain ⟨ia,ha⟩ := pair_total ht n
  obtain ⟨ib,hb⟩ := rs_centered ht n
  let m := ∫ x, rsum t x ∂ensemble n
  have point (x : Input n) :
      diagDev t (t*stieltjes n t) x ^2 ≤ pairMass t x / 2 + t^2*(rsum t x - m)^2 := by
    have e : ∑ i, matH t x i i = t * rsum t x := by
      rw [← sum_l ht]
      simp only [matH,Matrix.smul_apply,smul_eq_mul,axL,sq,mul_assoc,Finset.mul_sum]
    have h := diag_variation (fun i => matH t x i i) (t*stieltjes n t)
    rw [e,stieltjes,show dim n * (t*(m/dim n)) = t*m by have hp := dim_pos n; field_simp,
      ← mul_sub,mul_pow] at h
    exact h
  have hi := (ia.div_const 2).add (ib.const_mul (t^2))
  let D := diagDev (n:=n) t (t*stieltjes n t)
  have id' := dev_int ht (t*stieltjes n t) n
  have id2 : Integrable (fun x => D x^2) (ensemble n) :=
    hi.mono' (id'.aemeasurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact point x)
  have h := (mean_sq_le id' id2).trans (integral_mono id2 hi point)
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.div_const _) (ib.const_mul _),integral_div,integral_const_mul] at h
  apply le_sqrt_of_sq_le
  have he : t^2*((1/t)^2 * dim n) = dim n := by field_simp
  linarith only [h,ha,he,mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

theorem typical_diagonal (ht : 0 < t) :
    Tendsto (fun n => (∫ x, diagDev t (t*mpRoot t) x ∂ensemble n) / dim n)
      atTop (𝓝 0) := by
  have htop : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n => √(3*dim n)/dim n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => (3:ℝ)/dim n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    have eq (n) : √(3*dim n)/dim n = √(3/dim n) := by
      have hp := dim_pos n
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3),sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
      field_simp
      rw [sq_sqrt hp.le]
    simp_rw [eq]
    simpa using hi.sqrt
  have hb := (((gaussian_axis_limit ht).const_mul t).sub_const (t*mpRoot t)).abs
  rw [sub_self,abs_zero] at hb
  have he := ha.add hb
  rw [add_zero] at he
  apply squeeze_zero _ _ he
  · intro n
    exact div_nonneg (integral_nonneg fun x => sum_nonneg fun i _ => abs_nonneg _) (dim_pos _).le
  intro n
  let c := t*stieltjes n t
  let b := t*mpRoot t
  have point (x : Input n) : diagDev t b x ≤ diagDev t c x + dim n * |c-b| := by
    have h := Finset.sum_le_sum (s:=univ) fun i _ => abs_sub_le (matH t x i i) c b
    simpa [diagDev,dim,Finset.sum_add_distrib] using h
  have h := integral_mono (dev_int ht b n)
    ((dev_int ht c n).add (integrable_const (dim n * |c-b|))) point
  simp only [Pi.add_apply] at h
  rw [integral_add (dev_int ht c n) (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have hp := dim_pos n
  change _ / dim n ≤ _ + |c-b|
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact h.trans (add_le_add (dev_center ht n) (le_of_eq (mul_comm _ _)))

end
end Polar

#print axioms Polar.hsq_int
#print axioms Polar.pair_second
#print axioms Polar.h_mass
#print axioms Polar.pair_int
#print axioms Polar.pair_total
#print axioms Polar.diag_variation
#print axioms Polar.dev_int
#print axioms Polar.dev_center
#print axioms Polar.typical_diagonal
