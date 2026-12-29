import Transcript
import Mathlib.MeasureTheory.Integral.MeanInequalities
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal Classical
namespace Polar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [MeasurableSpace H]
local notation "μ" => stdGaussian E

def est (s : State E H) (x : E) := s.m (s.hist x)

omit [BorelSpace E] in
lemma est_meas (s : State E H) : Measurable (est s) := s.mm.comp s.mhist

omit [BorelSpace E] in
lemma est_res (s : State E H) (x : E) :
    s.R (s.hist x) (est s x) = 0 := by
  have h := congrArg (s.R (s.hist x)) (s.res x)
  rw [map_sub,s.idem] at h
  exact sub_eq_self.mp h

omit [BorelSpace E] in
lemma est_le (s : State E H) (x : E) : ‖est s x‖ ≤ ‖x‖ := by
  have h : ⟪est s x,s.R (s.hist x) x⟫_ℝ = 0 := by
    rw [← s.symm,est_res,inner_zero_left]
  have he : x = est s x + s.R (s.hist x) x := by
    rw [← s.res]; unfold est; abel
  have eq := congrArg (fun v : E => ‖v‖^2) he
  simp only [norm_add_sq_real,h] at eq
  nlinarith only [eq,sq_nonneg ‖s.R (s.hist x) x‖,norm_nonneg x,norm_nonneg (est s x)]

lemma est_sq_int (s : State E H) : Integrable (fun x => ‖est s x‖^2) μ := by
  have h : Integrable (fun x : E => ‖x‖^2) μ :=
    (IsGaussian.memLp_id μ (2:ℕ) (by simp)).integrable_norm_pow (by decide)
  refine h.mono' ((est_meas s).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (est_le s x) _

theorem posterior_integral (s : State E H) {f : H × E → ℝ} (mf : Measurable f)
    (hi : Integrable (fun x => f (s.hist x,x)) μ) :
    (∫ x, f (s.hist x,x) ∂μ) =
      ∫ x, ∫ z, f (s.hist x,est s x + s.R (s.hist x) z) ∂μ ∂μ := by
  let a := fun x => (s.hist x,x)
  let b := fun y : E × E => (s.hist y.1, est s y.1 + s.R (s.hist y.1) y.2)
  have ma : Measurable a := s.mhist.prodMk measurable_id
  have mb : Measurable b := (s.mhist.comp measurable_fst).prodMk
    (((est_meas s).comp measurable_fst).add
      (s.mr.comp ((s.mhist.comp measurable_fst).prodMk measurable_snd)))
  have e : (μ).map a = ((μ).prod (μ)).map b := by
    apply Measure.ext_of_lintegral
    intro g mg
    rw [lintegral_map mg ma,lintegral_map mg mb,lintegral_prod (fun y => g (b y)) (mg.comp mb).aemeasurable]
    exact s.law _ mg
  have ia : Integrable f ((μ).map a) :=
    (integrable_map_measure mf.aestronglyMeasurable ma.aemeasurable).mpr hi
  rw [e] at ia
  have ib := (integrable_map_measure mf.aestronglyMeasurable mb.aemeasurable).mp ia
  calc
    _ = ∫ y, f y ∂(μ).map a := (integral_map ma.aemeasurable mf.aestronglyMeasurable).symm
    _ = ∫ y, f (b y) ∂(μ).prod (μ) := by rw [e,integral_map mb.aemeasurable mf.aestronglyMeasurable]
    _ = _ := integral_prod _ ib

lemma line_energy (v : E) :
    (∫ z, ‖lineProj v z‖^2 ∂μ) = if v = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · simp [hv,line_formula]
  rw [ite_eq_right hv]
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian,
    innerSL_apply_norm] at h
  simp only [sub_zero,innerSL_apply_apply] at h
  have e (z : E) : ‖lineProj v z‖^2 = ⟪v,z⟫_ℝ^2 / ‖v‖^2 := by
    rw [line_formula,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have hne := norm_ne_zero_iff.mpr hv
    field_simp
  simp_rw [e]
  rw [integral_div,h,div_self (by positivity)]

lemma step_sq (s : State E H) (a : H → E) (ha : Measurable a) (x : E) :
    ‖est (observe s a ha) x‖^2 = ‖est s x‖^2 +
      ‖lineProj (s.R (s.hist x) (a (s.hist x))) (x-est s x)‖^2 := by
  let h := s.hist x
  let v := s.R h (a h)
  have e : est (observe s a ha) x = est s x + lineProj v (x-est s x) := by
    rw [(scalar_transcript (s.R h) (a h) x (est s x) (s.symm h) (s.idem h) (s.res x)).1]
    rfl
  have ho : ⟪est s x,lineProj v (x-est s x)⟫_ℝ = 0 := by
    rw [line_formula,real_inner_smul_right]
    unfold v h
    rw [← s.symm,est_res,inner_zero_left,mul_zero]
  rw [e,norm_add_sq_real,ho,mul_zero,add_zero]

theorem energy_increment (s : State E H) (a : H → E) (ha : Measurable a) :
    (∫ x, ‖est (observe s a ha) x‖^2 ∂μ) =
      (∫ x, ‖est s x‖^2 ∂μ) +
      ∫ x, (if s.R (s.hist x) (a (s.hist x)) = 0 then (0:ℝ) else 1) ∂μ := by
  let v := fun h => s.R h (a h)
  have mv : Measurable v := s.mr.comp (measurable_id.prodMk ha)
  let g := fun y : H × E => ‖lineProj (v y.1) (y.2 - s.m y.1)‖^2
  have mg : Measurable g := by
    have := s.mm
    unfold g
    simp only [line_formula]
    fun_prop
  have eq (x) : g (s.hist x,x) = ‖est (observe s a ha) x‖^2 - ‖est s x‖^2 := by
    rw [step_sq,add_sub_cancel_left]
    rfl
  have hi : Integrable (fun x => g (s.hist x,x)) μ := by
    simp_rw [eq]
    exact (est_sq_int _).sub (est_sq_int _)
  have h := posterior_integral s mg hi
  have hv (x z : E) : g (s.hist x,est s x + s.R (s.hist x) z) =
      ‖lineProj (v (s.hist x)) z‖^2 := by
    unfold g est v
    simp only [add_sub_cancel_left,(line_nested _ _ (s.symm _) (s.idem _)).1]
  simp_rw [eq,hv,line_energy] at h
  rw [integral_sub (est_sq_int _) (est_sq_int _)] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem adaptive_energy (q : Policy E) (k : ℕ) :
    (∫ x, ‖est (play q k) x‖^2 ∂μ) ≤ k := by
  induction k with
  | zero => simp [play,est,initial]
  | succ k ih =>
    rw [play,Nat.cast_succ]
    refine le_trans (energy_increment (play q k) (q.query k) (q.meas k)).le ?_
    apply add_le_add ih
    have eq : (1:ℝ) = ∫ _ : E, (1:ℝ) ∂μ := by simp
    conv_rhs => rw [eq]
    apply integral_mono_of_nonneg _ (integrable_const _)
    · filter_upwards with x
      split <;> norm_num
    · filter_upwards with x
      split <;> norm_num

end
end Polar

#print axioms Polar.est_meas
#print axioms Polar.est_res
#print axioms Polar.est_le
#print axioms Polar.est_sq_int
#print axioms Polar.posterior_integral
#print axioms Polar.line_energy
#print axioms Polar.step_sq
#print axioms Polar.energy_increment
#print axioms Polar.adaptive_energy
