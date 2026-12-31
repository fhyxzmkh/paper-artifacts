import V8Math.TravelSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P R : Measure ℝ}

theorem travel_swap (hp : FullCDF P) (hr : FullCDF R)
    (hd : Integrable (fun x => (transportMap P R x-x)^2) P)
    (hi : Integrable (fun t => |cdf P t-cdf R t| * |transportMap P R t-t|)) :
    (∫ x, (transportMap P R x-x)^2 ∂P)/2 ≤
      ∫ t, |cdf P t-cdf R t| * |transportMap P R t-t| := by
  let _ := hp.prob
  have hm := travelCost_meas (hp.preserving hr).measurable
  have ht : Integrable (travelCost (transportMap P R)) (P.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun t => (travel_vertical hp hr t).1),?_⟩
    simp_rw [Real.norm_of_nonneg (travelCost_nonneg _ _),fun t => (travel_vertical hp hr t).2]
    exact hi
  have he := integral_prod_symm _ ht
  simp_rw [fun t => (travel_vertical hp hr t).2] at he
  rw [← he,integral_prod _ ht,← integral_div]
  exact integral_mono (hd.div_const 2) ht.integral_prod_left
    (travel_horizontal (hp.increasing hr).monotone (hp.continuous_map hr))

theorem travel_young {g : ℝ} (hg : 0 < g) (a b : ℝ) :
    |a| * |b| ≤ b^2*g/4 + a^2/g := by
  field_simp
  nlinarith [sq_nonneg (2*|a|-g*|b|),sq_abs a,sq_abs b,
    show g^2*|b|^2 = g^2*b^2 by rw [sq_abs]]

theorem travel_bound (hp : FullCDF P) (hr : FullCDF R) {g : ℝ → ℝ}
    (hg : ∀ t, 0 < g t)
    (hd : Integrable (fun x => (transportMap P R x-x)^2) P)
    (hv : Integrable (fun t => (transportMap P R t-t)^2*g t))
    (he : (∫ t, (transportMap P R t-t)^2*g t) = ∫ x, (transportMap P R x-x)^2 ∂P)
    (hk : Integrable (fun t => (cdf P t-cdf R t)^2/g t)) :
    (∫ x, (transportMap P R x-x)^2 ∂P) ≤ 4*∫ t, (cdf P t-cdf R t)^2/g t := by
  have hm : Continuous (fun t => |cdf P t-cdf R t| * |transportMap P R t-t|) :=
    (hp.cont.sub hr.cont).abs.mul ((hp.continuous_map hr).sub continuous_id).abs
  have hu := (hv.div_const 4).add hk
  have hi := hu.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact travel_young (hg t) _ _)
  have hh := (travel_swap hp hr hd hi).trans
    (integral_mono hi hu (fun t => travel_young (hg t) _ _))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hv.div_const 4) hk,integral_div,he] at hh
  linarith only [hh]

end
end V8.RealModel
