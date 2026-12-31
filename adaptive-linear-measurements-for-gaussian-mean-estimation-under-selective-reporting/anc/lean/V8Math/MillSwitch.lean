import V8Math.MillPairMotion
import V8Math.GainStrips

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millCuts (t x u : ℝ) :=
  let a := 2*t-u
  (cutStrip (0.127*√2+a) (x-u) ∪ cutStrip (-(0.127*√2)+a) (x-u)) ∪
  (cutStrip (1.64*√2+a) (x-u) ∪ cutStrip (-(1.64*√2)+a) (x-u))

theorem millCuts_meas (t x u : ℝ) : MeasurableSet (millCuts t x u) :=
  ((cutStrip_meas _ _).union (cutStrip_meas _ _)).union
    ((cutStrip_meas _ _).union (cutStrip_meas _ _))

theorem millStrip_cost {P : Measure ℝ} (hp : MillLaw P) (c x : ℝ) :
    P.real (cutStrip c x) ≤ 0.405*|x| := by
  have h₀ : 1.012*phi 0 ≤ 0.405 := by linarith only [capBiasUnit_density,biasUnit_upper]
  exact (hp.event _).trans ((mul_le_mul_of_nonneg_left (cutStrip_cost c x)
    (by norm_num : (0:ℝ) ≤ 1.012)).trans (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)))

theorem millCuts_cost {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MillLaw P) (t x u : ℝ) :
    P.real (millCuts t x u) ≤ 4*0.405*|x-u| := by
  unfold millCuts
  dsimp only
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
    (measureReal_union_le _ _)).trans ?_)
  exact (add_le_add (add_le_add (millStrip_cost hp _ _) (millStrip_cost hp _ _))
    (add_le_add (millStrip_cost hp _ _) (millStrip_cost hp _ _))).trans_eq (by ring)

theorem millPair_gate (t x y : ℝ) :
    millPair t x y ∈ millGate ↔
      0.127*√2 < |x+y-2*t| ∧ |x+y-2*t| < 1.64*√2 := by
  simp only [millGate,mem_ofPred_eq,millPair,abs_div,abs_of_nonneg (sqrt_nonneg _),
    lt_div_iff₀ (by positivity : (0:ℝ) < √2),div_lt_iff₀ (by positivity : (0:ℝ) < √2)]

theorem millCuts_stable {t x u y : ℝ} (hy : y ∉ millCuts t x u) :
    millPair t x y ∈ millGate ↔ millPair t u y ∈ millGate := by
  simp only [millCuts,mem_union,not_or] at hy
  have he {c : ℝ} (h : y ∉ cutStrip (c+(2*t-u)) (x-u)) :
      (x+y-2*t < c ↔ u+y-2*t < c) ∧ (c < x+y-2*t ↔ c < u+y-2*t) := by
    obtain ⟨h₁,h₂⟩ := cutStrip_avoid h
    constructor <;> constructor <;> intro hx
    · have := h₁.mp (by linarith);linarith
    · have := h₁.mpr (by linarith);linarith
    · have := h₂.mp (by linarith);linarith
    · have := h₂.mpr (by linarith);linarith
  have h₁ := he hy.1.1
  have h₂ := he hy.1.2
  have h₃ := he hy.2.1
  have h₄ := he hy.2.2
  rw [millPair_gate,millPair_gate,lt_abs,lt_abs,abs_lt,abs_lt]
  grind

end
end V8.RealModel
