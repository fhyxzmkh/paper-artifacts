import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace Paper

open Set Topology Filter

noncomputable def hermiteMomentCurve (k : ℕ) (m : ℝ) : Fin k → ℝ :=
  fun j => m^(j.val+1)

def momentCurveGains {k : ℕ} (K : Set (Fin k → ℝ)) : Set ℝ :=
  {m | 0 ≤ m ∧ hermiteMomentCurve k m ∈ K}

theorem continuous_hermiteMomentCurve (k : ℕ) : Continuous (hermiteMomentCurve k) := by
  unfold hermiteMomentCurve
  fun_prop

theorem isCompact_momentCurveGains {k : ℕ} (hk : 0 < k) {K : Set (Fin k → ℝ)} (hK : IsCompact K) :
    IsCompact (momentCurveGains K) := by
  classical
  let j : Fin k := ⟨0,hk⟩
  have hKj : IsCompact ((fun y : Fin k → ℝ => y j) '' K) := hK.image (continuous_apply j)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hKj.isBounded
  have hclosed : IsClosed (momentCurveGains K) :=
    isClosed_Ici.inter (hK.isClosed.preimage (continuous_hermiteMomentCurve k))
  apply (isCompact_Icc (a := (0 : ℝ)) (b := r)).of_isClosed_subset hclosed
  intro m hm
  refine ⟨hm.1,?_⟩
  have hj : m ∈ (fun y : Fin k → ℝ => y j) '' K := by
    refine ⟨hermiteMomentCurve k m,hm.2,?_⟩
    simp [hermiteMomentCurve,j]
  have h := hr hj
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hm.1] at h
  exact h

theorem exists_positive_greatest_momentCurveGain {k : ℕ} (hk : 0 < k)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) (h0 : 0 ∈ interior K) :
    ∃ m : ℝ, 0 < m ∧ IsGreatest (momentCurveGains K) m := by
  have hcenter : hermiteMomentCurve k 0 = 0 := by
    funext j
    simp [hermiteMomentCurve,zero_pow (Nat.succ_ne_zero j.val)]
  have hn : K ∈ 𝓝 (hermiteMomentCurve k 0) := hcenter ▸ mem_interior_iff_mem_nhds.mp h0
  have hpre : {m : ℝ | hermiteMomentCurve k m ∈ K} ∈ 𝓝 (0 : ℝ) :=
    (continuous_hermiteMomentCurve k).continuousAt.preimage_mem_nhds hn
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hpre
  have hm : ε/2 ∈ momentCurveGains K := by
    refine ⟨by positivity,hb ?_⟩
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨m,hmax⟩ := (isCompact_momentCurveGains hk hK).exists_isGreatest ⟨ε/2,hm⟩
  exact ⟨m,(show 0 < ε/2 by positivity).trans_le (hmax.2 hm),hmax⟩

end Paper

