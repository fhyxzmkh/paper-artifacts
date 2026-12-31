import V8Math.EdgeRayDecay
import V8Math.RayCauchy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def major (b : Bool) (y : ℝ) :=
  rayAverage b p.rate (fun x => p.err x^2/p.g x) y / p.rate

theorem major_nonneg (b : Bool) (y : ℝ) : 0 ≤ p.major b y :=
  div_nonneg (rayAverage_nn b _ (fun x => div_nonneg (sq_nonneg (p.err x)) (p.gp x).le) _)
    p.rate_pos.le

theorem major_integral (b : Bool) :
    Integrable (p.major b) ∧ (∫ y, p.major b y) = (2*p.v/p.B)^2*p.J := by
  have hm : Measurable (fun x => p.err x^2/p.g x) := (p.errc.measurable.pow_const 2).div
    p.gc.measurable
  obtain ⟨hi,he⟩ := rayAverage_int b p.rate_pos hm p.err_chi.1
    (fun x => div_nonneg (sq_nonneg _) (p.gp x).le)
  refine ⟨hi.div_const _,?_⟩
  unfold major
  rw [integral_div,he,rate,J,div_div_eq_mul_div,div_div_eq_mul_div]
  ring

theorem major_le {b : Bool} {y : ℝ} (hy : y ∈ p.raySet b) :
    cdfCost p.ν p.law y ≤ p.major b y := by
  change p.K y ^ 2 / p.g y ≤ _
  rw [p.ray_K hy]
  have he : (∫ x in raySide b y, p.err x)^2/p.g y ≤ p.major b y :=
    ray_weighted b p.rate_pos p.errc.measurable p.gp p.err_chi.1 y
      (fun _ hx => p.ray_density hy hx)
  exact he

theorem ray_cost (b : Bool) :
    Integrable ((p.raySet b).indicator (cdfCost p.ν p.law)) ∧
    (∫ y, (p.raySet b).indicator (cdfCost p.ν p.law) y) ≤ (2*p.v/p.B)^2*p.J := by
  have hn := indicator_nonneg (s := p.raySet b) (fun y _ => p.K_cost_nn y)
  have h : (p.raySet b).indicator (cdfCost p.ν p.law) ≤ p.major b := by
    intro y
    by_cases hy : y ∈ p.raySet b
    · rw [indicator_of_mem hy]
      exact p.major_le hy
    · rw [indicator_of_notMem hy]
      exact p.major_nonneg _ _
  obtain ⟨hi,he⟩ := p.major_integral b
  have ht := hi.mono' (p.K_cost_meas.indicator (p.raySet_meas b)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hn x)).le.trans (h x))
  exact ⟨ht,(integral_mono ht hi h).trans_eq he⟩

end Edge

end
end V8.RealModel
