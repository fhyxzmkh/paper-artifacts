import V8Math.MillPayoff

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampWeight (t d z : ℝ) := 1-t*millRamp d z
def rampPDF (t d x : ℝ) := phi (x-t*millBeta d) * rampWeight t d (x-t*millBeta d)
def rampSlope (d z : ℝ) := if |z| < d then 1/d else 0
def rampScore (t d x : ℝ) :=
  t*millBeta d-t*rampSlope d (x-t*millBeta d)/rampWeight t d (x-t*millBeta d)

theorem rampWeight_eq (t d : ℝ) : rampWeight t d = shapeWeight t (millTilt d) := by
  ext x
  simp [rampWeight,shapeWeight,millTilt,sub_eq_add_neg]

theorem millSignal_neg (t d : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    millSignal (-t) d = (millSignal t d).map (fun x => -x) := by
  have he : shapeWeight (-t) (millTilt d) = shapeWeight t (millRamp d) := by
    ext z; simp [shapeWeight,millTilt]
  rw [mill_reflected ht,millSignal,shapeLaw,he]
  simp only [neg_mul,← sub_eq_add_neg]
  rfl

theorem millSignal_zero (d : ℝ) : millSignal 0 d = standardG := by
  simp [millSignal,shapeLaw,shapeWeight]

theorem millRamp_cont (d : ℝ) : Continuous (millRamp d) := by unfold millRamp;fun_prop

theorem millDensity_eq (t d x : ℝ) :
    millDensity t d x = shiftLikelihood (t*millBeta d) x*rampWeight t d (x-t*millBeta d) := by
  rw [rampWeight_eq];rfl

theorem millDensity_cont (t d : ℝ) : Continuous (millDensity t d) := by
  simp_rw [funext (millDensity_eq t d)]
  unfold shiftLikelihood rampWeight
  have hm := millRamp_cont d
  fun_prop

theorem rampPDF_cont (t d : ℝ) : Continuous (rampPDF t d) :=
  (phi_cont.comp (continuous_id'.sub continuous_const)).mul
    (continuous_const.sub (continuous_const.mul
      ((millRamp_cont d).comp (continuous_id'.sub continuous_const))))

variable {t : ℝ}

theorem rampWeight_range (ht : |t| ≤ 0.012) (d z : ℝ) :
    rampWeight t d z ∈ Icc (0.988:ℝ) 1.012 := by
  have h : |t*millRamp d z| ≤ 0.012 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (millRamp_bound d z)).trans ht
  unfold rampWeight
  exact ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩

theorem rampWeight_pos (ht : |t| ≤ 0.012) (d z : ℝ) : 0 < rampWeight t d z :=
  lt_of_lt_of_le (by norm_num) (rampWeight_range ht d z).1

theorem rampPDF_pos (ht : |t| ≤ 0.012) (d x : ℝ) : 0 < rampPDF t d x :=
  mul_pos (phi_pos _) (rampWeight_pos ht _ _)

theorem millDensity_pos (ht : |t| ≤ 0.012) (d x : ℝ) : 0 < millDensity t d x := by
  rw [millDensity_eq]
  exact mul_pos (exp_pos _) (rampWeight_pos ht _ _)

theorem mill_signed_band (ht : |t| ≤ 0.012) (d : ℝ) :
    InBand (t*millBeta d) |t| (millSignal t d) := by
  rcases le_total 0 t with hx|hx
  · rw [abs_of_nonneg hx] at *
    exact millSignal_band ⟨hx,by linarith⟩ d
  have hs : -t ∈ Icc (0:ℝ) 1 := by rw [abs_of_nonpos hx] at ht;exact ⟨by linarith,by linarith⟩
  have h := (millSignal_band hs d).reflect
  rw [← millSignal_neg _ _ hs,neg_neg,neg_mul,neg_neg] at h
  rwa [abs_of_nonpos hx]

end
end V8.RealModel
