import V8Math.PlaneIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

def radiusWeight (q r : ℝ) := r*(q/π)*Real.exp (-q*r^2)
def radiusSurvival (q u : ℝ) := Real.exp (-q*u^2)/(2*π)

theorem radiusSurvival_deriv (q u : ℝ) :
    HasDerivAt (radiusSurvival q) (-radiusWeight q u) u := by
  have h := ((((hasDerivAt_id' u).pow 2).const_mul (-q)).exp.div_const (2*π))
  unfold radiusSurvival radiusWeight
  convert h using 1
  norm_num
  ring

theorem radiusSurvival_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (radiusSurvival q) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have ht := tendsto_neg_atTop_atBot.comp (h.const_mul_atTop hq)
  have hh := (Real.tendsto_exp_atBot.comp ht).div_const (2*π)
  unfold radiusSurvival
  simpa only [Function.comp_def,neg_mul,zero_div] using hh

theorem radiusWeight_nonneg {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) : 0 ≤ radiusWeight q u := by
  unfold radiusWeight
  positivity

theorem radiusWeight_int {q : ℝ} (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (radiusWeight q) (Ioi u) ∧
    (∫ r in Ioi u, radiusWeight q r) = radiusSurvival q u := by
  have hd : ∀ x ∈ Ici u, HasDerivAt (radiusSurvival q) (-radiusWeight q x) x :=
    fun x _ => radiusSurvival_deriv q x
  have hn : ∀ x ∈ Ioi u, -radiusWeight q x ≤ 0 :=
    fun x hx => neg_nonpos.mpr (radiusWeight_nonneg hq (hu.trans (le_of_lt hx)))
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd hn (radiusSurvival_limit hq)
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn (radiusSurvival_limit hq)
  rw [integral_neg,zero_sub,neg_inj] at he
  exact ⟨by simpa only [Pi.neg_def,neg_neg] using hi.neg,he⟩

theorem radiusWeight_mass {q : ℝ} (hq : 0 < q) :
    (∫ r, radiusWeight q r * (2*π) ∂positiveAxis) = 1 := by
  rw [positiveAxis,integral_mul_const,(radiusWeight_int hq (le_refl 0)).2,radiusSurvival]
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero]
  exact div_mul_cancel₀ _ (by positivity)

end
end V8.RealModel
