import V8Math.GainMargins

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

def GainSeparation {ι : Type*} (F : Filter ι) (N m : ι → ℕ) (ε : ι → ℝ) (lam s : ℝ) :=
  limsup (fun i => twoBatchMinimax (N i) (m i) (ε i)/(capBiasUnit*ε i)^2) F <
      1-s*signVariance*lam ∧
  1-s*signVariance*lam ≤ liminf (fun i =>
    fixedMinimax (N i) ⌈s*m i⌉₊ (ε i)/(capBiasUnit*ε i)^2) F

theorem paper_gain_limit {ι : Type*} {F : Filter ι} [F.NeBot] {N m : ι → ℕ}
    {ε : ι → ℝ} {lam : ℝ} (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) (hl : lam ∈ Ioc (0:ℝ) 0.01) :
    GainSeparation F N m ε lam 1 ∧
    (lam ≤ 0.001 → GainSeparation F N m ε lam 1.04) := by
  have hd : ∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i) :=
    (gain_ready hs hp he hn hm).mono fun _ h => h.2.2
  have hu := gain_adaptive_limit hs hp he hn hm hl.1
  constructor
  · refine ⟨hu.trans_lt ?_,gain_fixed_limit zero_lt_one hd he hn hm⟩
    linarith only [gain_strict_margin hl,hl.1]
  · intro hc
    exact ⟨hu.trans_lt (gain_extra_margin ⟨hl.1,hc⟩),
      gain_fixed_limit (by norm_num) hd he hn hm⟩

theorem gain_rounded :
    gainLimiting 0.001 < 0.99962064 ∧ 0.99962207 < 1-1.04*signVariance*0.001 := by
  constructor
  · have h := gain_limiting_bound (lam := 0.001) ⟨by norm_num,by norm_num⟩
    linarith only [h,gainInfo_bounds.1]
  · unfold signVariance
    linarith only [biasUnit_bounds.1]

end
end V8.RealModel
