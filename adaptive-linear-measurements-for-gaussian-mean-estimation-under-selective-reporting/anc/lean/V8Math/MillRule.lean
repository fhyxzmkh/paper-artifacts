import V8Math.MillPilotEnd

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millGate := {x : ℝ | 0.127 < |x| ∧ |x| < 1.64}
def millScore (x : ℝ) := capBiasUnit*x-millRamp 0.038 x

theorem millGate_meas : MeasurableSet millGate :=
  (measurableSet_lt (measurable_const (a := (0.127:ℝ))) continuous_id'.abs.measurable).inter
    (measurableSet_lt continuous_id'.abs.measurable (measurable_const (a := (1.64:ℝ))))

theorem millScore_meas : Measurable millScore :=
  (measurable_id'.const_mul _).sub (millRamp_meas _)

def millRule : GainRule := ⟨millGate,millScore,millGate_meas,millScore_meas⟩
def millAt (t : ℝ) (p : Group3) := millRule.value (translateTriple (-t) p)
def millA (h : ℝ → ℝ) (z : ℝ) :=
  (∫ p, millAt (millUnit*z) p ∂gainLaw 0.012 h)/0.012
def millB2 (h : ℝ → ℝ) (z : ℝ) :=
  ∫ p, millAt (millUnit*z) p^2 ∂gainLaw 0.012 h

theorem millScore_odd (x : ℝ) : millScore (-x) = -millScore x := by
  rw [millScore,millScore,millRamp_odd];ring

theorem gainMean_odd (x : ℝ) : gainMean (-x) = -gainMean x := by
  rw [gainMean,gainMean,oddGaussianTail_odd];ring

theorem millRule_meas : Measurable millRule.value := by
  have hm : Measurable groupU := by unfold groupU;fun_prop
  exact Measurable.ite (hm millGate_meas)
    ((millScore_meas.comp measurable_fst).add (millScore_meas.comp measurable_snd.fst))
    ((gainMean_meas.comp hm).add (millScore_meas.comp measurable_snd.snd))

theorem millRule_odd (p : Group3) : millRule.value (-p) = -millRule.value p := by
  have he : groupU (-p) ∈ millRule.split ↔ groupU p ∈ millRule.split := by
    change groupU (-p) ∈ millGate ↔ groupU p ∈ millGate
    simp [millGate,groupU_neg]
  rw [GainRule.value,GainRule.value]
  by_cases h : groupU p ∈ millRule.split
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    simp only [millRule,Prod.fst_neg,Prod.snd_neg,millScore_odd]
    ring
  rw [ite_eq_right (he.not.mpr h),ite_eq_right h]
  simp only [millRule,groupU_neg,gainMean_odd,Prod.snd_neg,millScore_odd]
  ring

theorem millAt_joint : Measurable (Function.uncurry millAt) :=
  millRule_meas.comp (show Measurable (fun p : ℝ × Group3 => translateTriple (-p.1) p.2) by
    unfold translateTriple;fun_prop)

theorem millAt_meas (t : ℝ) : Measurable (millAt t) :=
  millRule_meas.comp (translateTriple_meas _)

theorem millAt_reflect (t : ℝ) (p : Group3) : millAt (-t) (-p) = -millAt t p := by
  have he : translateTriple (- -t) (-p) = -translateTriple (-t) p := by
    ext <;> simp [translateTriple] <;> ring
  rw [millAt,millAt,he,millRule_odd]

end
end V8.RealModel
