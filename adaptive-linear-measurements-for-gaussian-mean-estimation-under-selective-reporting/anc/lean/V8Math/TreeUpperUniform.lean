import V8Math.TreeReplayExceptional
import V8Math.TreeRiskAssembly
import V8Math.TreeReplayWeightedMoments

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace V8.RealModel
noncomputable section

def treeParameters (n l : ℕ) (ε t D : ℝ) : TreeSearchParameters :=
  ⟨n,⌈(n:ℝ)/t^2⌉₊,l,t,D,ranks t ε⟩

theorem tree_upper_uniform_of_remainders
    (hBlocks : ∀ {n l : ℕ} {ε t D : ℝ}, Ranks.Zone n ε t → 1 ≤ D →
      0 < (treeParameters n l ε t D).blocks)
    (hOverflow : ∀ {n l : ℕ} {ε t D : ℝ} (_z : Ranks.Zone n ε t), 1 ≤ D →
      let c := treeParameters n l ε t D
      (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (2048/3)*radius ε^2/t^5)
    (hShortage : ∀ {n : ℕ} {ε t : ℝ}, Ranks.Zone n ε t →
      exp (-(ranks t ε:ℝ)/10) ≤ 12000*radius ε^2/t^6)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ D T : ℝ, 16384 ≤ D ∧ 128 ≤ T ∧
      ∀ {n : ℕ} {ε t : ℝ}, Ranks.Zone n ε t → T ≤ t → ∀ l : ℕ,
        let c := treeParameters n l ε t D
        c.strategy.Fits (l+1) ∧ c.strategy.Subsets ∧
        (c.totalReports:ℝ) ≤ n+2*n/t^2 ∧ (c.budget:ℝ) ≤ 28*D*n/roundWeight l t ∧
        c.strategy.risk ε ≤ radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by
  obtain ⟨β,ρ,hβ,hρ,hC⟩ := Search.correction_allowances (C:=49) (show 0 < ξ/3 by positivity)
  rw [show √(49:ℝ)=7 by rw [show (49:ℝ)=(7:ℝ)^2 by norm_num,sqrt_sq (by norm_num)],show 4*(7:ℝ)*ρ=28*ρ by ring] at hC
  obtain ⟨H,ζ,K,hH,hζ,hζ1,hK,hEnv⟩ :=
    Search.cap_envelopes_small (C:=64) (by norm_num) hβ hρ
  obtain ⟨D₀,T₀,hD₀,hT₀,hMom⟩ := TreeSearchParameters.fixedPilot_weightedCount_moments hζ hζ1
  obtain ⟨D₁,hD₁,hCost⟩ := TreeSearchParameters.extraMeanCost_sum_uniform
  obtain ⟨T₁,hOracle⟩ := Ranks.tail_midpoint_components_upper_uniform (show 0 < ξ/3 by positivity)
  let D := max D₀ D₁
  let T := max T₀ (max T₁ (max √K (45000000/ξ)))
  have hD : 16384 ≤ D := hD₀.trans (le_max_left _ _)
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D,T,hD,hT₀.trans (le_max_left _ _),?_⟩
  intro n ε t z ht l c
  have hTt : 1 ≤ t := by linarith [z.big]
  have hKb : √K ≤ t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have hKt : K ≤ (ranks t ε:ℝ) := by
    have hs := pow_le_pow_left₀ (sqrt_nonneg _) hKb 2
    rw [sq_sqrt (zero_le_one.trans hK)] at hs
    exact hs.trans z.k_low
  obtain ⟨hHK,hEnvB,hEnvS⟩ := hEnv _ hKt
  have hExtra := hCost c (le_max_right _ _) hTt
  have hPilot : c.pilotCount = ⌈(n:ℝ)/t^2⌉₊ := rfl
  have hReports : (c.totalReports:ℝ) ≤ n+2*n/t^2 := by
    change ((n+⌈(n:ℝ)/t^2⌉₊:ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    exact add_le_add le_rfl z.pilot_sample_overhead
  have hBudget : (c.budget:ℝ) ≤ 28*D*n/roundWeight l t := z.treeQueryLimit_uniform l hD1
  refine ⟨c.strategy_fits,c.strategy_subsets,hReports,hBudget,?_⟩
  have hRiskT : 45000000/ξ ≤ t :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have hOracleT : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  refine c.risk_from_conditional_moments z hξ hD (hBlocks z hD1) rfl hPilot hExtra hβ.le hρ.le hC
    (hOverflow z hD1) (hShortage z) hRiskT (fun hp => hOracle z hOracleT hp) ?_
  intro μ P hp hμ pilot hgood
  let _ := hp.1
  have hM := hMom c (le_max_left _ _) ((le_max_left _ _).trans ht) hp hμ z.sel pilot hgood
  have hn : 0 < n := by exact_mod_cast z.np
  exact Search.weighted_midpoint_error (c.fixedPilot_idealWeight_meas pilot) measurable_snd
    (fun w i => c.idealWeight_nonneg (c.appendPilot pilot w) i) hp hμ ⟨z.sel.1.le,z.sel.2⟩
    hn z.big z.cut.pos hζ (by norm_num) (zero_lt_one.trans_le hH) hHK hρ.le hEnvB hEnvS hM.1 hM.2

theorem tree_upper_uniform {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ D T : ℝ, 16384 ≤ D ∧ 128 ≤ T ∧
      ∀ {n : ℕ} {ε t : ℝ}, Ranks.Zone n ε t → T ≤ t → ∀ l : ℕ,
        let c := treeParameters n l ε t D
        c.strategy.Fits (l+1) ∧ c.strategy.Subsets ∧
        (c.totalReports:ℝ) ≤ n+2*n/t^2 ∧ (c.budget:ℝ) ≤ 28*D*n/roundWeight l t ∧
        c.strategy.risk ε ≤ radius ε^2*(1/t^2-2/t^4+ξ/t^4) :=
  tree_upper_uniform_of_remainders
    (fun {n l ε t D} z hD => (treeParameters n l ε t D).blocks_pos_zone z hD)
    (fun {n l ε t D} z hD => (treeParameters n l ε t D).cost_overflow_remainder z hD)
    (fun z => z.shortage_exponential_remainder) hξ

end
end V8.RealModel
