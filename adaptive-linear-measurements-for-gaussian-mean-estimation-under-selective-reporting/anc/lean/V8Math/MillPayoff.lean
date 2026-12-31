import V8Math.MillCharge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {d : ℝ} {p : ℕ}
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : (J → ℝ) → ℝ}

theorem mill_rank_payoff (h : MillRange (Fintype.card I) p d)
    (hs : CenterSpace 0.1 B) (ho : OrthoRows B) (hm : Fintype.card J ≤ p)
    (hp : CenterAlt P (0.012*millBeta d) (millY 0.012 d/2))
    (hq : CenterAlt Q (0.012*millBeta d) (millY 0.012 d/2))
    (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    let a := 0.012*millBeta d
    let n := Fintype.card I
    let gap := millC n p d - |millCross P Q B (millAxis0 I 0.1)|
    a^2*(millBracket n p d+2*millW n d*gap)+(1-millUnit^2-millB d)/(n+100) ≤
      (centerRisk B 0.1 a ψ P+centerRisk B 0.1 (-a) ψ Q)/2 := by
  have hu := h.shift.1.trans_le h.shift.2.1
  have ht : (0:ℝ) < 0.1 := by norm_num
  have hh := mill_envelope h.alpha_range.1 (h.alpha_range.2.trans (by norm_num))
    h.B_range.1 h.sq_shift h.cost.le (millL_sq hs ho ht hu)
    (mill_observed_charge h hs ho hm hp hq) (mill_rank_power h hs ho hm hp hq)
  have hb := hh.trans (mill_risk ho (hs.available ho) hu ht.le hp hq mψ bψ)
  rw [le_div_iff₀ (sq_pos_of_pos hu)] at hb
  have he : centerW (Fintype.card I) (0.012*millBeta d) 0.1^2 * (0.012*millBeta d)^2 =
      1/(Fintype.card I+100) := by
    rw [centerW,div_pow,mul_pow,Real.sq_sqrt (by positivity),
      show (1:ℝ)/0.1^2 = 100 by norm_num,one_pow,one_div,mul_inv, mul_right_comm,
      inv_mul_cancel₀ (sq_pos_of_pos hu).ne',one_mul,one_div]
  rw [add_mul,mul_assoc (1-millUnit^2-millB d),he,mul_one_div] at hb
  dsimp only [millBracket]
  linarith only [hb]

end
end V8.RealModel
