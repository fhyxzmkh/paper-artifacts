import V8Math.MillOrthogonal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ u η : ℝ}
  {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [Fintype J] in
theorem axisPower_zero (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (B : J → Option I → ℝ) :
    axisPower P Q B 0 = 0 := by
  rw [axisPower,forecastPower,← forecast_square (centerRead_meas B) (fairDir_lp hp hq 0)]
  have he (x : Bool × ((I → ℝ) × ℝ)) : fairDir 0 x = 0 := by
    change rowRead (0 : Option I → ℝ) _ = 0
    simp [rowRead]
  simp_rw [he,mul_zero,integral_zero]

theorem millAxis0_power (hs : CenterSpace τ B) (ho : OrthoRows B)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) :
    signPower P Q B + axisPower P Q B (millAxis0 I τ) ≤ 2*((Fintype.card J+1)*η) := by
  classical
  let A := fun _ : Unit => millAxis0 I τ
  have h : OrthoRows (Sum.elim B A) := by
    intro x y
    change rowRead (Sum.elim B A x) (Sum.elim B A y) = _
    rcases x with i|⟨⟩ <;> rcases y with j|⟨⟩
    · simpa [rowRead] using ho i j
    · simpa [A] using millAxis0_silent hs i
    · rw [rowRead_symm];simpa [A] using millAxis0_silent hs j
    · simpa [A] using millAxis0_norm I τ
  have hu := center_joint_entropy (B := B) (A := A) h hp hq he
  have hl : 0 ≤ leverage (Sum.elim B A) none := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : sampleTrace (Sum.elim B A) ≤ Fintype.card J+(1:ℝ) := by
    rw [center_observed_trace h,Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one]
    exact sub_le_self _ hl
  simp only [A,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh he) (by norm_num))

theorem mill_two_power (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) :
    signPower P Q B + (axisPower P Q B (millAxis0 I τ) + axisPower P Q B (millAxis1 B u τ)) ≤
      2*((Fintype.card J+1)*η) := by
  by_cases hl : millL B u τ = 0
  · rw [millAxis1,hl,inv_zero,zero_smul,axisPower_zero hp hq,add_zero]
    exact millAxis0_power hs ho hp hq he
  have hh := center_joint_entropy (B := B) (A := millAxes B u τ)
    (millAxes_ortho hs ho ht hu hl) hp hq he
  rw [millAxes_trace hs ho ht hu hl] at hh
  simpa [millAxes] using hh

end
end V8.RealModel
