import V8Math.ShapeReflect

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {h : ℝ → ℝ} {ε : ℝ} {n : ℕ}

theorem shiftedGroup_reflect (t : ℝ) (p : Group3) :
    shiftedGroup (-t) (-p) = -shiftedGroup t p := by
  unfold shiftedGroup
  rw [← groupT_odd]
  simp only [Prod.fst_neg,Prod.snd_neg,mul_neg,neg_sub_neg,neg_sub,Prod.neg_mk]

theorem actualMoment_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) (k : ℕ) :
    actualMoment ε (reflectShape h) (-t) k = (-1)^k*actualMoment ε h t k := by
  have hv := (actualGroup_reflect hh he).integral_comp' (fun p => shiftedGroup (-t) p^k)
  change (∫ p, shiftedGroup (-t) (-p)^k ∂actualGroup ε h) =
    actualMoment ε (reflectShape h) (-t) k at hv
  rw [← hv]
  have eq (p : Group3) : shiftedGroup (-t) (-p)^k = (-1)^k*shiftedGroup t p^k := by
    rw [shiftedGroup_reflect,← mul_pow,neg_one_mul]
  simp_rw [eq]
  rw [integral_const_mul]
  rfl

theorem capConditional_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (z : ℝ) :
    capConditional ε (reflectShape h) (-z) = capConditional ε h z := by
  unfold capConditional actualA actualB
  rw [mul_neg (capBiasUnit*ε),actualMoment_reflect hh he,actualMoment_reflect hh he]
  ring

theorem goodRisk_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (n : ℕ) :
    goodRisk n ε (reflectShape h) = goodRisk n ε h := by
  have hv := (goodLaw_reflect hh he n).integral_comp'
    (fun y => capConditional ε (reflectShape h) (pilotZ n ε y))
  change (∫ y, capConditional ε (reflectShape h) (pilotZ n ε (-y)) ∂goodLaw n ε h) =
    goodRisk n ε (reflectShape h) at hv
  simp_rw [pilotZ_neg,capConditional_reflect hh he] at hv
  exact hv.symm

theorem goodRisk_bound (hp : PilotBand n ε) (hh : BandShape h) :
    capSquare ε*goodRisk n ε h+4*(pilotLaw n ε h).real (pilotGood n ε h)ᶜ ≤ capU (n+48) ε := by
  have h₁ : goodRisk n ε h+0.001*ε^4 ≤ normalizedU n ε := by
    rcases le_total 0 (shapeBias h) with h₀|h₀
    · exact goodRisk_nonneg_bias hp hh h₀
    · rw [← goodRisk_reflect hh hp.unit n]
      exact goodRisk_nonneg_bias hp hh.reflect (by rw [shapeBias_reflect];linarith)
  have h₂ : 0 ≤ capSquare ε := by unfold capSquare;positivity
  rw [← normalizedU_eq hp]
  linarith only [mul_le_mul_of_nonneg_left h₁ h₂,pilotGood_risk hp hh]

end
end V8.RealModel
