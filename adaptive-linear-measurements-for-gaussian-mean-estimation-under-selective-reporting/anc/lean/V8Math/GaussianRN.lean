import V8Math.KLDual
import V8Math.EntropyProduct

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

def gaussianRN (P : Measure ℝ) (x : ℝ) := (P.rnDeriv standardG x).toReal
theorem gaussianRN_meas (P : Measure ℝ) : Measurable (gaussianRN P) :=
  (P.measurable_rnDeriv standardG).ennreal_toReal

variable {P : Measure ℝ} [IsProbabilityMeasure P]

theorem gaussianRN_one (ha : P ≪ standardG) : gMass (gaussianRN P) = 1 :=
  (Measure.integral_toReal_rnDeriv ha).trans probReal_univ

theorem gaussianRN_first (ha : P ≪ standardG) : gFirst (gaussianRN P) = ∫ x, x ∂P := by
  unfold gFirst
  simp_rw [mul_comm _ (gaussianRN P _)]
  exact integral_rnDeriv_smul ha (f := fun x => x)

theorem gaussianRN_ent (ha : P ≪ standardG) :
    gEnt (gaussianRN P) = (klDiv P standardG).toReal := by
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  exact integral_rnDeriv_smul ha (f := llr P standardG)

theorem gaussianRN_weight (hk : klDiv P standardG ≠ ⊤) :
    EntropyWeight (gaussianRN P) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hk
  have hl : Integrable (fun x => gaussianRN P x*Real.log (gaussianRN P x)) standardG :=
    (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  have hp : ∀ x, 0 ≤ gaussianRN P x := fun _ => ENNReal.toReal_nonneg
  refine ⟨gaussianRN_meas _,hp,Measure.integrable_toReal_rnDeriv,?_,hl,by
    rw [gaussianRN_one ha];norm_num⟩
  have he : Integrable (fun x => Real.exp |x|) standardG := by
    have hh : Integrable (fun x => Real.exp (1*x)+Real.exp (-1*x)) standardG :=
      (integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)
    refine hh.mono' (show Measurable (fun x : ℝ => Real.exp |x|) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,one_mul,neg_one_mul]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply (hl.add he).mono' (measurable_id'.mul (gaussianRN_meas P)).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖x*gaussianRN P x‖ ≤ gaussianRN P x * Real.log (gaussianRN P x)+Real.exp |x|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp x),mul_comm]
  exact (entropy_fenchel (hp x) |x|).trans (sub_le_self _ (hp x))

theorem integrable_of_gaussian_entropy (hk : klDiv P standardG ≠ ⊤) :
    Integrable (fun x => x) P := by
  have hi := (gaussianRN_weight hk).first
  simp_rw [mul_comm _ (gaussianRN P _)] at hi
  exact (integrable_toReal_rnDeriv_mul_iff (klDiv_ne_top_iff.mp hk).1).mp hi

variable {I : Type} [Fintype I] {q : I → Measure ℝ} [∀ i, IsProbabilityMeasure (q i)]

theorem gaussianRN_pi (hk : ∀ i, klDiv (q i) standardG ≠ ⊤) :
    Measure.pi q = (gaussianRows I).withDensity
      (fun x => ENNReal.ofReal (independentWeight (fun i => gaussianRN (q i)) x)) := by
  have hf := fun i => gaussianRN_weight (hk i)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (independentWeight_int hf).restrict
      (ae_of_all _ (independentWeight_nonneg hf))]
  have he (i : I) : q i (s i) =
      ENNReal.ofReal (∫ y in s i, gaussianRN (q i) y ∂standardG) := by
    unfold gaussianRN
    rw [Measure.setIntegral_toReal_rnDeriv (klDiv_ne_top_iff.mp (hk i)).1,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [he]
  rw [gaussianRows,Measure.restrict_pi_pi]
  unfold independentWeight
  rw [integral_fintype_prod_eq_prod (fun i => gaussianRN (q i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hf i).nonneg)]

end
end V8.RealModel
