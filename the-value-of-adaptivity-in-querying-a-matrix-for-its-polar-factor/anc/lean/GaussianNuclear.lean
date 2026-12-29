import GaussianTrace
import EigKernel
open Matrix Real MeasureTheory Filter Topology Finset Set
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Sq" => (J → J → ℝ)

def energySq (x : Sq) := (∑ i, ∑ j, (x i j)^2) / dim n
def nucMean (x : Sq) := (∑ i, sv (Matrix.of x) i) / dim n
def integr (x : Sq) (t : ℝ) := trKernel (Matrix.of x) t / dim n

lemma energy_int (n : ℕ) : Integrable energySq (ensemble n) :=
  (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    entry_sq_int i j).div_const _

lemma energy_one (n : ℕ) : (∫ x, energySq x ∂ensemble n) = 1 := by
  unfold energySq
  rw [integral_div,← sum_ev (entry_sq_int (n:=n))]
  simp_rw [entry_second]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,dim]
  field_simp

lemma integr_meas (n : ℕ) :
    Measurable (Function.uncurry (integr (n:=n))) := by
  let A := fun z : (Fin (n+1) → Fin (n+1) → ℝ) × ℝ => reg z.2 (Matrix.of z.1)
  have ca : Continuous A := by
    have c := (mat_cont n).comp (continuous_fst (Y:=ℝ))
    unfold A reg
    exact (continuous_snd.pow 2 |>.smul continuous_const).add (c.matrix_transpose.mul c)
  have hm : Measurable (fun z : (Fin (n+1) → Fin (n+1) → ℝ) × ℝ => (res z.2 (Matrix.of z.1)).trace) := by
    change Measurable (fun z => ((A z)⁻¹).trace)
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,trace_smul,smul_eq_mul]
    exact ca.matrix_det.measurable.inv.mul ca.matrix_adjugate.matrix_trace.measurable
  exact (measurable_const.sub ((measurable_snd.pow_const 2).mul hm)).div_const _

lemma integr_bound (x : Sq) {t : ℝ} (ht : 0 < t) :
    ‖integr x t‖ ≤ (1+energySq x)*(1/(1+t^2)) := by
  have hp := dim_pos n
  rw [integr,trKernel_eq ht,norm_div,Real.norm_of_nonneg hp.le]
  have b := sum_le_sum (s:=univ) (fun i _ => kernel_majorant (sv (Matrix.of x) i) t)
  apply le_trans (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans b) hp.le)
  rw [← sum_mul,sum_add_distrib,sv_energy]
  simp only [energySq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,
    mul_one,Matrix.of_apply]
  unfold dim
  exact le_of_eq (by field_simp)

lemma integr_joint (n : ℕ) :
    Integrable (Function.uncurry (integr (n:=n))) ((ensemble n).prod posLine) := by
  refine (((integrable_const (1:ℝ)).add (energy_int n)).mul_prod cauchy_weight).mono'
    (integr_meas n).aestronglyMeasurable ?_
  have h : ∀ᵐ z ∂((ensemble n).prod posLine), 0 < z.2 :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  exact h.mono fun z hz => integr_bound z.1 hz

lemma nuc_formula (x : Sq) :
    (∫ t, integr x t ∂posLine) = nucMean x * (π/2) := by
  have h : ∀ᵐ t ∂posLine, integr x t =
      (∑ i, resolventKernel (sv (Matrix.of x) i) t)/dim n :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by rw [integr,trKernel_eq ht]
  rw [integral_congr_ae h,integral_div,integral_finsetSum]
  · have he (i : J) :
        (∫ t, resolventKernel (sv (Matrix.of x) i) t ∂posLine) =
        sv (Matrix.of x) i * (π/2) := by
      unfold posLine
      rw [kernel_integral,abs_of_nonneg (show 0 ≤ sv (Matrix.of x) i from sqrt_nonneg _)]
    simp_rw [he]
    rw [← sum_mul,nucMean]
    ring
  · intro i _
    refine (cauchy_weight.const_mul (1+sv (Matrix.of x) i ^2)).mono' ?_
      (ae_of_all _ (fun t => kernel_majorant _ t))
    exact (by unfold resolventKernel; fun_prop : Measurable _).aestronglyMeasurable

lemma mean_integr {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ x, integr x t ∂ensemble n) = 1 - t*stieltjes n t := by
  have e (x : Fin (n+1) → Fin (n+1) → ℝ) :
      integr x t = (dim n - t * rsum t x) / dim n := by
    simp [integr,trKernel,dim,rsum,sq,mul_assoc]
  simp_rw [e]
  rw [integral_div,integral_sub (integrable_const _) ((rs_int ht n).const_mul t),
      integral_const_mul,stieltjes]
  simp only [integral_const,probReal_univ,one_smul]
  have hp := dim_pos n
  field_simp

lemma mean_dom {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖∫ x, integr x t ∂ensemble n‖ ≤ 2*(1/(1+t^2)) := by
  have hi := ((integrable_const (1:ℝ)).add (energy_int n)).mul_const (1/(1+t^2))
  have hj : Integrable (fun x => integr x t) (ensemble n) :=
    hi.mono' ((integr_meas n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => integr_bound x ht)
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono hj.norm hi (fun x => integr_bound x ht)
  simp only [Pi.add_apply] at h
  rw [integral_mul_const,integral_add (integrable_const _) (energy_int n),energy_one n] at h
  simpa [one_add_one_eq_two] using h

lemma nuc_integrable (n : ℕ) : Integrable nucMean (ensemble n) := by
  have h : Integrable (fun x => ∫ t, integr x t ∂posLine) (ensemble n) :=
    (integr_joint n).integral_prod_left
  simp_rw [nuc_formula] at h
  have hx : π/2 ≠ 0 := by positivity
  simpa only [mul_div_cancel_right₀ _ hx] using h.div_const (π/2)

theorem gaussian_nuclear_mean :
    Tendsto (fun n => ∫ x, nucMean x ∂ensemble n) atTop (𝓝 (8/(3*π))) := by
  have cv : Tendsto (fun n => ∫ t, ∫ x, integr x t ∂ensemble n ∂posLine)
      atTop (𝓝 (∫ t, mpRoot t ^ 2 ∂posLine)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => 2*(1/(1+t^2)))
      (fun n => (integr_joint n).integral_prod_right.aestronglyMeasurable)
      (cauchy_weight.const_mul 2)
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mean_dom ht n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp_rw [mean_integr ht]
    rw [show (mpRoot t)^2 = 1 - t * mpRoot t by linarith [mpRoot_eq t]]
    exact tendsto_const_nhds.sub ((gaussian_axis_limit ht).const_mul t)
  have eq (n : ℕ) : (∫ t, ∫ x, integr x t ∂ensemble n ∂posLine) =
      (∫ x, nucMean x ∂ensemble n) * (π/2) := by
    rw [← integral_integral_swap (f:=integr) (integr_joint n)]
    simp_rw [nuc_formula]
    rw [integral_mul_const]
  have hp : (∫ t, mpRoot t ^ 2 ∂posLine) = 4/3 := mp_normalization
  simp_rw [eq,hp] at cv
  have hx : π/2 ≠ 0 := by positivity
  simpa only [mul_div_cancel_right₀ _ hx,show (4/3:ℝ)/(π/2)=8/(3*π) by ring]
    using cv.div_const (π/2)

end
end Polar

#print axioms Polar.energy_int
#print axioms Polar.energy_one
#print axioms Polar.integr_meas
#print axioms Polar.integr_bound
#print axioms Polar.integr_joint
#print axioms Polar.nuc_formula
#print axioms Polar.mean_integr
#print axioms Polar.mean_dom
#print axioms Polar.nuc_integrable
#print axioms Polar.gaussian_nuclear_mean
