import V8Math.MillSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ u : ℝ}

def millAxes (B : J → Option I → ℝ) (u τ : ℝ) (b : Bool) :=
  if b then millAxis0 I τ else millAxis1 B u τ

theorem millAxes_ortho (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hl : millL B u τ ≠ 0) :
    OrthoRows (Sum.elim B (millAxes B u τ)) := by
  classical
  have h (j : J) (b : Bool) : rowRead (B j) (millAxes B u τ b) = 0 := by
    cases b
    · exact millAxis1_silent hs ho u j
    · exact millAxis0_silent hs j
  intro x y
  change rowRead (Sum.elim B (millAxes B u τ) x) (Sum.elim B (millAxes B u τ) y) = _
  rcases x with j|b <;> rcases y with k|c
  · simpa [rowRead] using ho j k
  · simpa using h j c
  · rw [rowRead_symm]
    simpa using h k b
  · cases b <;> cases c <;> simp [millAxes]
    · exact millAxis1_norm hs ho ht hu hl
    · exact millAxis1_cross hs ho ht u
    · rw [rowRead_symm];exact millAxis1_cross hs ho ht u
    · exact millAxis0_norm _ _

theorem millAxes_leverage (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hl : millL B u τ ≠ 0) :
    leverage (Sum.elim B (millAxes B u τ)) none = 1 := by
  have h : leverage (Sum.elim B (millAxes B u τ)) none = leverage B none +
      (millAxis0 I τ none ^ 2 + millAxis1 B u τ none ^ 2) := by
    simp [leverage,Fintype.sum_sum_type,millAxes]
  have hv : millV B u τ*(u/τ) = leftoverSd B none := by
    rw [millV,centerLoad];field_simp
  rw [h,millAxis0_last I ht hu,millAxis1_last hs ho ht hu hl,mul_pow,mul_pow,
    ← add_mul,millL_sq hs ho ht hu,add_sub_cancel,← mul_pow,hv,
    center_sd_square (hs.available ho)]
  ring

theorem millAxes_trace (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hl : millL B u τ ≠ 0) :
    sampleTrace (Sum.elim B (millAxes B u τ)) = Fintype.card J + (1:ℝ) := by
  rw [center_observed_trace (millAxes_ortho hs ho ht hu hl),millAxes_leverage hs ho ht hu hl,
    Fintype.card_sum,Fintype.card_bool]
  push_cast
  ring

end
end V8.RealModel
