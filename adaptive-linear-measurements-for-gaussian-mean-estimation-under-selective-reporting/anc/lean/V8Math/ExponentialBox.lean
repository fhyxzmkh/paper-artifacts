import V8Math.GaussianCut

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

set_option maxRecDepth 5000

def expOK (x a b : ℚ) : Bool :=
  decide (-10 ≤ x ∧ x ≤ 10 ∧ a+1/10^21 ≤ expRat x 61 ∧ expRat x 61 ≤ b-1/10^21)

def logOK (x a b : ℚ) : Bool :=
  decide (0 < x ∧ -10 ≤ a ∧ a ≤ 10 ∧ -10 ≤ b ∧ b ≤ 10 ∧
    expRat a 61 ≤ x-1/10^21 ∧ x+1/10^21 ≤ expRat b 61)

theorem cut_sandwich {a b c e : ℝ} (h : |a-b| ≤ e) (he : e < 1/10^21) :
    (b ≤ c-1/10^21 → a < c) ∧ (c+1/10^21 ≤ b → c < a) := by
  obtain ⟨hh,hk⟩ := abs_le.mp h
  constructor <;> intro <;> linarith

theorem expOK_sound (x a b : ℚ) (h : expOK x a b = true) :
    (a:ℝ) < Real.exp x ∧ Real.exp x < (b:ℝ) := by
  unfold expOK at h
  obtain ⟨hx,hu,ha,hb⟩ := of_decide_eq_true h
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast [expRat_cast] at hx' hu' ha' hb'
  have he := expCut_sixty (abs_le.mpr ⟨hx',hu'⟩)
  exact ⟨(cut_sandwich he polyError_small).2 ha',(cut_sandwich he polyError_small).1 hb'⟩

theorem logOK_sound (x a b : ℚ) (h : logOK x a b = true) :
    (a:ℝ) < Real.log x ∧ Real.log x < (b:ℝ) := by
  unfold logOK at h
  obtain ⟨hx,ha,hA,hb,hB,hl,hu⟩ := of_decide_eq_true h
  have hx' := (Rat.cast_lt (K := ℝ)).mpr hx
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hA' := (Rat.cast_le (K := ℝ)).mpr hA
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hB' := (Rat.cast_le (K := ℝ)).mpr hB
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast [expRat_cast] at hx' ha' hA' hb' hB' hl' hu'
  rw [Real.lt_log_iff_exp_lt hx',Real.log_lt_iff_lt_exp hx']
  exact ⟨(cut_sandwich (expCut_sixty (abs_le.mpr ⟨ha',hA'⟩)) polyError_small).1 hl',
    (cut_sandwich (expCut_sixty (abs_le.mpr ⟨hb',hB'⟩)) polyError_small).2 hu'⟩

end
end V8.RealModel
