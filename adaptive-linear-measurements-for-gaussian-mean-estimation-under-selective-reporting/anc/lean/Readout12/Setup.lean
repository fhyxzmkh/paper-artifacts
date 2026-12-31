import V8Math.SignedMomentNumbers
import V8Math.SignedOutput

open MeasureTheory Real Set
set_option autoImplicit false

namespace V8.RealModel.Readout12
noncomputable section

def sampleSize : ℕ := 1000000
def groupCount : ℕ := 2898
def pilotCount : ℕ := sampleSize - 4 * groupCount
def epsilon : ℝ := 0.015

def normalizedGain : ℝ := 0.8 * ((groupCount : ℝ) * epsilon^2)
def gain : ℝ := capBiasUnit * normalizedGain

def contrastHalfRange : ℝ := 8
def smallHalfRange : ℝ := 1.05

abbrev Sample := SignedSite pilotCount groupCount → ℝ

def sampleLaw (P : Measure ℝ) : Measure Sample := Measure.pi fun _ => P

instance (P : Measure ℝ) [IsProbabilityMeasure P] : IsProbabilityMeasure (sampleLaw P) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : SignedSite pilotCount groupCount => P))

def avg (x : Fin groupCount → ℝ) : ℝ := (∑ j, x j) / groupCount

def idealBound : ℝ := 0.00012876
def readoutBound : ℝ := 0.000128893
def target : ℝ := 0.000129
def badBound : ℝ := 2.2e-11

def smallVariance : ℝ := (smallHalfRange / 4095)^2
def contrastVariance : ℝ := (contrastHalfRange / 4095)^2
def biasBound : ℝ := 0.42 * 0.8 * 1.5 * contrastVariance
def addedVariance : ℝ :=
  (1.08^2 + 0.42^2) * smallVariance + 0.42^2 * 1.5^2 * contrastVariance / groupCount

theorem gain_range : 0 ≤ gain ∧ gain < 0.42 := by
  have hnorm : 0 ≤ normalizedGain := by norm_num [normalizedGain, groupCount, epsilon]
  constructor
  · exact mul_nonneg biasUnit_pos.le hnorm
  · unfold gain
    exact (mul_le_mul_of_nonneg_right signed_bias_numeric hnorm).trans_lt
      (by norm_num [normalizedGain, groupCount, epsilon])

theorem readout_numeric :
    idealBound + 2 * √idealBound * biasBound + addedVariance + biasBound^2 + 4 * badBound <
      readoutBound := by
  have hs : √idealBound ≤ (0.01135 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [idealBound]
  have hb : 0 ≤ 2 * biasBound := by norm_num [biasBound, contrastVariance, contrastHalfRange]
  have h := mul_le_mul_of_nonneg_right hs hb
  have he : 2 * √idealBound * biasBound ≤ 2 * (0.01135 : ℝ) * biasBound := by
    simpa only [mul_comm (2 : ℝ), mul_assoc] using h
  calc
    _ ≤ idealBound + 2 * (0.01135 : ℝ) * biasBound + addedVariance + biasBound^2 + 4 * badBound := by
      linarith only [he]
    _ < _ := by
      norm_num [idealBound, biasBound, contrastVariance, contrastHalfRange, addedVariance,
        smallVariance, smallHalfRange, groupCount, badBound, readoutBound]

end
end V8.RealModel.Readout12
