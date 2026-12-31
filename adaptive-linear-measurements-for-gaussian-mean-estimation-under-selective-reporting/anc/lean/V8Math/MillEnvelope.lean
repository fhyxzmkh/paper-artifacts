import V8Math.MillCross

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {x v w W l K C F y b a u r T : ℝ}

theorem mill_quadratic (hx : 0 ≤ x) (hk : x ≤ K) (hw : 0 ≤ w) (hW : w ≤ W)
    (hC : 0 ≤ C) (he : l^2 = v^2-w^2) :
    x+v^2*(K-x)+2*(w*C+l*√(x*(K-x))) ≤
      (1-(W^2+2*K))*x+(W^2+2*K)*K+2*W*C+(1/2+K)*l^2 := by
  have hs : 0 ≤ x*(K-x) := mul_nonneg hx (sub_nonneg.mpr hk)
  have h₁ : 2*l*√(x*(K-x)) ≤ l^2/2+2*K*(K-x) := by
    linarith only [sq_nonneg (l-2*√(x*(K-x))),Real.sq_sqrt hs,sq_nonneg (K-x)]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hW 2) (sub_nonneg.mpr hk)
  have h₃ : v^2*(K-x) ≤ W^2*(K-x)+l^2*K := by
    linarith only [h₂,mul_nonneg (sq_nonneg l) hx,congrArg (fun t => t*(K-x)) he]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hW hC]

theorem mill_envelope (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hu : u^2 ≤ T) (hcost : T+K+b ≤ 1/2) (he : l^2 = v^2-w^2)
    (hx : x ≤ r+b*v^2)
    (hf : F ≤ (1-a)*x+a*K+2*W*C+(1/2+K)*l^2) :
    1-(1-a)*r-a*K-2*W*C+(1-T-b)*w^2 ≤ 1+(1-u^2)*v^2-F := by
  have hh : (1-a)*x ≤ (1-a)*r+b*v^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha'),
      mul_nonneg ha (mul_nonneg hb (sq_nonneg v))]
  have h' : (1/2+K)*l^2 ≤ (1-T-b)*(v^2-w^2) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hcost]) (sq_nonneg _)
  linarith only [hh,h',hf,mul_le_mul_of_nonneg_right hu (sq_nonneg v)]

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ η : ℝ}
  {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem mill_power_bound (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (hu : 0 < u)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η)
    (hk : 2*((Fintype.card J+1)*η) ≤ K)
    (hc : |millCross P Q B (millAxis0 I τ)| ≤ C) :
    forecastPower (centerPair I P Q) (centerRead B) (millTarget B u τ) ≤
      signPower P Q B + millV B u τ^2*(K-signPower P Q B) +
      2*(centerW (Fintype.card I) u τ * C +
        millL B u τ * √(signPower P Q B*(K-signPower P Q B))) := by
  have hm := mill_joint_one ho (hs.available ho) hp hq he
  have ha : axisPower P Q B (residualRow B none) ≤ K-signPower P Q B := by linarith only [hm,hk,he]
  have h0 : 0 ≤ axisPower P Q B (millAxis0 I τ) := forecastPower_nonneg _ _ _
  have h1 : axisPower P Q B (millAxis1 B u τ) ≤ K-signPower P Q B := by
    linarith only [mill_two_power hs ho ht hu hp hq he,hk,h0]
  have h2 := mill_cross_cs hp hq B (millAxis1 B u τ)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ signPower P Q B from forecastPower_nonneg _ _ _)
  rw [mill_power_identity hs ho ht hu hp hq]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hc) (centerW_nonneg _ hu _))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h2.trans (sqrt_le_sqrt h3)))
        (sqrt_nonneg _))) (by norm_num))

end
end V8.RealModel
