import V8Math.GainFixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {ι : Type*} {F : Filter ι} [F.NeBot] {N m : ι → ℕ} {ε : ι → ℝ} {s lam : ℝ}

theorem gain_fixed_limit (hs : 0 < s) (hd : ∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i))
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) :
    1-s*signVariance*lam ≤ liminf (fun i =>
      fixedMinimax (N i) ⌈s*m i⌉₊ (ε i)/(capBiasUnit*ε i)^2) F := by
  let L (i : ι) := 1-(s*(m i*ε i^2)+ε i^2)*(signVariance+ε i^2)
  have ht : Tendsto L F (𝓝 (1-s*signVariance*lam)) := by
    have hv := (tendsto_const_nhds (x := (1:ℝ))).sub
      (((hm.const_mul s).add (he.pow 2)).mul ((he.pow 2).const_add signVariance))
    rw [show 1-s*signVariance*lam = 1-(s*lam+0^2)*(signVariance+0^2) by ring]
    exact hv
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_ ht.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_eventually_le F (x := 4) ?_)
  · filter_upwards [hd] with i hi
    exact gain_fixed_lower hi.2.2 hs.le _ _
  · filter_upwards [hd,hn.eventually (eventually_ge_atTop 1)] with i hi hN
    have hp : 0 < (m i:ℝ) := by exact_mod_cast hi.1
    exact gain_fixed_bounded hi.2.2 hN (Nat.ceil_pos.mpr (mul_pos hs hp))

end
end V8.RealModel
