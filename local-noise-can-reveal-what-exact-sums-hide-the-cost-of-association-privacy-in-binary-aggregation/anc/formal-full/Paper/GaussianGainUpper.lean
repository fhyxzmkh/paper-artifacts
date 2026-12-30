import Paper.GaussianGainLimit
import Paper.GaussianGainDiscreteBody
import Paper.GaussianBodySupportLimit
import Paper.GaussianInteriorSmoothing
import Mathlib.Topology.Order.LiminfLimsup

open Filter Topology
open scoped Asymptotics

set_option autoImplicit false

namespace Paper

theorem gaussianMomentCapacity_upper_gain_limsup_along {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n) (hTend : Tendsto T atTop atTop)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hLeak : 2 ≤ k → (fun n : ℕ => D (Q n) (N n)) =o[atTop]
      (fun n : ℕ => (N n : ℝ)^(1 - (k : ℝ)/2))) :
    limsup (fun n => (∑ t, μ n t) / Real.sqrt (T n : ℝ)) atTop ≤
      gaussianMomentCapacity k (Real.exp ε) := by
  let G (n : ℕ) := (∑ t, μ n t) / Real.sqrt (T n : ℝ)
  let R := Real.exp ε
  have hR : 1 < R := Real.one_lt_exp_iff.2 hε
  have hG₀ (n : ℕ) : 0 ≤ G n :=
    div_nonneg (Finset.sum_nonneg fun t _ => ((hcal n) t).1.le) (Real.sqrt_nonneg _)
  have hG₁ (n : ℕ) : G n ≤ Real.sqrt (R-1) :=
    normalized_total_gain_le (Q n) (μ n) ε hε.le (hT n) (hQ n) (hcal n)
  have hBound : IsBoundedUnder (· ≤ ·) atTop G :=
    ⟨Real.sqrt (R-1), eventually_map.2 (Eventually.of_forall hG₁)⟩
  obtain ⟨φ,hφGain,hφ⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le atTop hG₀) hBound
  let m := limsup G atTop
  let v (n : ℕ) (j : Fin k) := ∑ u, (averagedMask (Q (φ n))).weight u *
    normalizedWalshLevel (j.val + 1) u
  have hVec : Tendsto v atTop (𝓝 (hermiteMomentCurve k m)) := by
    apply tendsto_pi_nhds.2
    intro j
    apply tendsto_averagedMask_expected_walshLevel_of_mixedGap
      (hT := fun n => hT (φ n)) (hTend.comp hφ) (fun n => Q (φ n)) (fun n => μ (φ n))
      hε.le (fun n => hQ (φ n)) (fun n => hcal (φ n)) (j.val+1) (by omega) hφGain
    intro h₂
    have hjk : j.val + 1 ≤ k := by have h := j.isLt; omega
    have hk₂ : 2 ≤ k := h₂.trans hjk
    exact (lemma5_mixed_moments_along hk₂ h₂ hjk N hN T hT Q μ hQ hcal (hLeak hk₂)).comp hφ
  have hm : hermiteMomentCurve k m ∈ gaussianMomentBody k R := by
    refine limit_mem_of_compactSupport (isCompact_gaussianMomentBody k R)
      (gaussianMomentBody_nonempty k hR.le) (convex_gaussianMomentBody k R)
      (K' := fun n => discreteHermiteMomentBody (T (φ n)) k R)
      (fun _ => compact_l2MomentBody _ _ _) (fun _ => l2MomentBody_nonempty _ hR.le _)
      hVec (Eventually.of_forall fun n => averagedMask_expected_walshLevel_mem_discreteBody _ (hQ (φ n)) k)
      ?_
    intro l
    exact (tendsto_discreteHermite_compactSupport hR.le l).comp (hTend.comp hφ)
  have hm₀ : 0 ≤ m := le_of_tendsto_of_tendsto' tendsto_const_nhds hφGain (fun n => hG₀ (φ n))
  exact (gaussianMomentCapacity_pos_and_isGreatest hk hR).2.2 (show m ∈
    momentCurveGains (gaussianMomentBody k R) from ⟨hm₀, hm⟩)

theorem gaussianMomentCapacity_upper_gain_limsup {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n) (hTend : Tendsto T atTop atTop)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hLeak : 2 ≤ k → (fun n : ℕ => D (Q n) n) =o[atTop]
      (fun n : ℕ => (n : ℝ)^(1 - (k : ℝ)/2))) :
    limsup (fun n => (∑ t, μ n t) / Real.sqrt (T n : ℝ)) atTop ≤
      gaussianMomentCapacity k (Real.exp ε) :=
  gaussianMomentCapacity_upper_gain_limsup_along hε hk id tendsto_id T hT hTend Q μ hQ hcal hLeak

theorem gaussianMomentCapacity_upper_gain_eventually_along {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : ℕ → ℕ) (hT : ∀ i, 0 < T i) (hTend : Tendsto T atTop atTop)
    (Q : ∀ i, Channel (T i)) (μ : ∀ i, Fin (T i) → ℝ)
    (hQ : ∀ i, PureLDP (Q i) ε) (hcal : ∀ i, Calibrated (Q i) (μ i))
    (hLeak : 2 ≤ k → (fun i : ℕ => D (Q i) (N i)) =o[atTop]
      (fun i : ℕ => (N i : ℝ)^(1 - (k : ℝ)/2))) :
    ∀ c : ℝ, gaussianMomentCapacity k (Real.exp ε) < c →
      ∀ᶠ i in atTop, (∑ t, μ i t) / Real.sqrt (T i : ℝ) < c := by
  let G (i : ℕ) := (∑ t, μ i t) / Real.sqrt (T i : ℝ)
  have hG₀ (i : ℕ) : 0 ≤ G i :=
    div_nonneg (Finset.sum_nonneg fun t _ => ((hcal i) t).1.le) (Real.sqrt_nonneg _)
  have hG₁ (i : ℕ) : G i ≤ Real.sqrt (Real.exp ε - 1) :=
    normalized_total_gain_le (Q i) (μ i) ε hε.le (hT i) (hQ i) (hcal i)
  have hBound : IsBoundedUnder (· ≤ ·) atTop G :=
    ⟨Real.sqrt (Real.exp ε - 1), eventually_map.2 (Eventually.of_forall hG₁)⟩
  exact (limsup_le_iff (isCoboundedUnder_le_of_le atTop hG₀) hBound).1
    (gaussianMomentCapacity_upper_gain_limsup_along hε hk N hN T hT hTend Q μ hQ hcal hLeak)

end Paper
