import Paper.SharpHighAsymptotic
import Paper.ExactBridge

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem exists_coordinate_normalized_gain_le_mean {T : ℕ} (hT : 0 < T)
    (μ : Fin T → ℝ) :
    ∃ t : Fin T, Real.sqrt (T : ℝ)*μ t ≤ (∑ s, μ s)/Real.sqrt (T : ℝ) := by
  let _ : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin T)) μ Finset.univ_nonempty
  refine ⟨t,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun i hi => ht i hi
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  calc
    Real.sqrt (T : ℝ)*μ t*Real.sqrt (T : ℝ) = (Real.sqrt (T : ℝ))^2*μ t := by ring
    _ = (T : ℝ)*μ t := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ ∑ s, μ s := hsum

theorem scaledCoordinateRisk_liminf_lower_of_gain_upper
    {n T : ℕ → ℕ} (Q : ∀ j, Channel (T j)) (μ : ∀ j, Fin (T j) → ℝ)
    {ε M : ℝ} (hM : 0 < M) (hP : ∀ j, PureLDP (Q j) ε) (hC : ∀ j, Calibrated (Q j) (μ j))
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (hGain : ∀ c : ℝ, M < c → ∀ᶠ j in atTop,
      (∑ t, μ j t) / Real.sqrt (T j) ≤ c) :
    ((1 / (4*M^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*coordinateRisk (n j) (Q j) : ℝ) : EReal)) atTop := by
  refine scaledRisk_liminf_lower_of_local_experiment .coordinate Q (fun _ => 0)
    hM hn hT hr tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) ?_
  intro K hK
  have hK₀ : 0 ≤ K := (sq_nonneg M).trans hK.le
  have hs : M < Real.sqrt K :=
    (sq_lt_sq₀ hM.le (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hK₀])
  filter_upwards [hT.eventually (eventually_gt_atTop 0), hGain (Real.sqrt K) hs] with j hj hg
  obtain ⟨t,ht⟩ := exists_coordinate_normalized_gain_le_mean hj (μ j)
  have hm := (hC j t).1.le
  have hμ := (calibrated_gain_lt_one_of_pureLDP (hC j) (hP j) t).le
  refine ⟨t,μ j t,⟨hm,hμ⟩,?_,rfl,μ j,hC j,rfl⟩
  have hu := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hm) (ht.trans hg) 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hK₀] at hu

end Paper
