import V8Math.FixedNecessary
import V8Math.FixedSiteLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {ι : Type*} {F : Filter ι} {u ε : ι → ℝ} {n : ι → ℕ} {b : ℝ}

theorem star_rounded (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop)
    (hb : 0 < b) (hn : ∀ᶠ i in F, |(n i:ℝ)-b*starBudget (ε i) (u i)| ≤ 1) :
    let t := fun i => fixedThreshold (n i) (ε i)
    Tendsto (fun i => t i/u i) F (𝓝 1) ∧
      Tendsto (fun i => t i^2-u i^2) F (𝓝 (2*log b-2)) ∧ Tendsto t F atTop := by
  intro t
  have hg := star_growth he hu
  have hm := budget_rounded hg hn
  have hs : ∀ᶠ i in F, FixedSite (n i) (ε i) (t i) := by
    filter_upwards [he,budget_positive hg hb hm] with i hi hp
    exact fixedThreshold_spec hi hp
  have hr := star_ratio_limit hs he hu hb hm
  refine ⟨hr,star_offset_limit hs he hu hb hm,tendsto_atTop.2 fun x => ?_⟩
  filter_upwards [hr.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    hu.eventually (eventually_ge_atTop (2*x)),hu.eventually (eventually_gt_atTop 0)] with i hi hx hp
  have hh := (le_div_iff₀ hp).mp hi
  linarith only [hh,hx]

def sharpLoss (ε t ξ : ℝ) := (radius ε)^2*(1/t^2+(-2+ξ)/t^4)
def targetExcess (ε u R : ℝ) := u^4/(radius ε)^2 * (R-(radius ε/u)^2)

theorem target_excess_identity {ε u t ξ : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2))
    (hu : 0 < u) (ht : 0 < t) :
    targetExcess ε u (sharpLoss ε t ξ) =
      -(t^2-u^2)*(u/t)^2+(-2+ξ)*(u/t)^4 := by
  have hr := (radius_bounds he.1 he.2).1
  unfold targetExcess sharpLoss
  field_simp
  ring

theorem star_rounded_loss (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop)
    (hb : 0 < b) (hn : ∀ᶠ i in F, |(n i:ℝ)-b*starBudget (ε i) (u i)| ≤ 1)
    {v : ι → ℝ} {ξ : ℝ} (hv : Tendsto v F (𝓝 ξ)) :
    Tendsto (fun i => targetExcess (ε i) (u i)
      (sharpLoss (ε i) (fixedThreshold (n i) (ε i)) (v i))) F (𝓝 (-2*log b+ξ)) := by
  obtain ⟨hr,ho,ht⟩ := star_rounded he hu hb hn
  have hi : Tendsto (fun i => u i/fixedThreshold (n i) (ε i)) F (𝓝 1) := by
    simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
  have h := (ho.neg.mul (hi.pow 2)).add ((hv.const_add (-2)).mul (hi.pow 4))
  rw [show -(2*log b-2)*(1:ℝ)^2+(-2+ξ)*1^4 = -2*log b+ξ by ring] at h
  apply h.congr'
  filter_upwards [he,hu.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with i hi' hp hq
  exact (target_excess_identity hi' hp hq).symm

end
end V8.RealModel
