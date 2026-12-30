import Paper.ConsistencyScales
import Paper.FeedbackProduct
import Paper.SharpFrontierA

set_option autoImplicit false

namespace Paper

open Filter Asymptotics
open scoped Topology

private theorem consistency_exact_mask (n T : ℕ) {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
      Regular q.channel γ B ∧ Dfb q n = 0 := by
  by_cases hT : 0 < T
  · let q := equalGainMask hε hT
    exact ⟨q, (equalGainMask_exact_private (n := n) hε hT).1,
      ⟨_, equalGainMask_calibrated hε hT⟩, q.channel_regular hγ hB,
      equalGainMask_Dfb_eq_zero hε hT⟩
  · have hZero : T = 0 := Nat.eq_zero_of_not_pos hT
    subst T
    let μ : Fin 0 → ℝ := fun t => Fin.elim0 t
    have hμ (t : Fin 0) : 0 ≤ μ t ∧ μ t ≤ 1 := Fin.elim0 t
    let q := productMask μ hμ
    have hInd := productMask_independentResponse μ hμ
    have hPriv : PureLDP q.channel ε :=
      (hInd.pureLDP_iff ε (fun t => Fin.elim0 t)).2 (by simpa using hε.le)
    exact ⟨q, hPriv, ⟨μ, productMask_calibrated μ hμ (fun t => Fin.elim0 t)⟩,
      q.channel_regular hγ hB, productMask_Dfb_eq_zero μ hμ (fun t => Fin.elim0 t)⟩

/-- A single feedback-feasible mask sequence achieves consistency for both decoders. -/
theorem superpolynomialTolerance_mask_sequence {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) :
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ μ, Calibrated (q j).channel μ) ∧
        Regular (q j).channel γ B ∧ Dfb (q j) (n j) ≤ consistencyTolerance (n j) (T j)) ∧
      (∀ A : ℝ, (fun j => Dfb (q j) (n j)) =o[atTop] (fun j => (n j : ℝ)^(-A))) ∧
      Tendsto (fun j => jointRisk (n j) (q j).channel) atTop (𝓝 0) ∧
      Tendsto (fun j => coordinateRisk (n j) (q j).channel) atTop (𝓝 0) := by
  classical
  obtain ⟨_, C, _, _, N, hN, hRate⟩ := arbitraryTolerance_rate ε γ B hε hγ hγ₁ hB
  let δ (j : ℕ) := consistencyTolerance (n j) (T j)
  let R (j : ℕ) := rateTarget (n j) (T j) (δ j)
  have hWitness (j : ℕ) : ∃ q : MaskLaw (T j),
      PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧ Regular q.channel γ B ∧
      Dfb q (n j) ≤ δ j ∧
      (N ≤ n j ∧ N ≤ T j →
        jointRisk (n j) q.channel ≤ C * R j ∧ coordinateRisk (n j) q.channel ≤ C * R j) := by
    by_cases hj : N ≤ n j ∧ N ≤ T j
    · have hδ := consistencyTolerance_mem (n j) (T j) (by omega)
      obtain ⟨_, _, _, _, q, hPriv, hCal, hReg, hFb, hJoint, hCoord⟩ :=
        hRate (n j) (T j) hj.1 hj.2 (δ j) hδ.1 hδ.2
      exact ⟨q, hPriv, hCal, hReg, hFb, fun _ => ⟨hJoint, hCoord⟩⟩
    · obtain ⟨q, hPriv, hCal, hReg, hExact⟩ := consistency_exact_mask (n j) (T j) hε hγ₁ hB
      have hδ : 0 ≤ δ j := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact ⟨q, hPriv, hCal, hReg, hExact.le.trans hδ, fun h => (hj h).elim⟩
  choose q hq using hWitness
  have hTpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually (eventually_gt_atTop 0)
  have hSmall : Tendsto (fun j => C * R j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (consistencyTolerance_rateTarget_tendsto_zero hn hTpos hr).const_mul C
  have hUpper : ∀ᶠ j in atTop,
      jointRisk (n j) (q j).channel ≤ C * R j ∧ coordinateRisk (n j) (q j).channel ≤ C * R j := by
    filter_upwards [hn.eventually (eventually_ge_atTop N), hT.eventually (eventually_ge_atTop N)]
      with j hnj hTj
    exact (hq j).2.2.2.2 ⟨hnj, hTj⟩
  have hNonneg : ∀ᶠ j in atTop,
      0 ≤ jointRisk (n j) (q j).channel ∧ 0 ≤ coordinateRisk (n j) (q j).channel := by
    filter_upwards [hTpos] with j hj
    let _ : Nonempty (Fin (T j)) := ⟨⟨0, hj⟩⟩
    exact ⟨jointRisk_nonneg _ _, coordinateRisk_nonneg _ _⟩
  refine ⟨q, fun j => ⟨(hq j).1, (hq j).2.1, (hq j).2.2.1, (hq j).2.2.2.1⟩, ?_,
    squeeze_zero' (hNonneg.mono fun _ h => h.1) (hUpper.mono fun _ h => h.1) hSmall,
    squeeze_zero' (hNonneg.mono fun _ h => h.2) (hUpper.mono fun _ h => h.2) hSmall⟩
  intro A
  have hFb : (fun j => Dfb (q j) (n j)) =O[atTop] (fun j => (n j : ℝ)^(-(A+1))) := by
    apply IsBigO.of_bound 1
    filter_upwards [consistencyTolerance_superpolynomial hn hr hTpos (A+1)] with j hj
    rw [Real.norm_of_nonneg (Dfb_nonneg _ _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      one_mul]
    exact (hq j).2.2.2.1.trans hj
  exact hFb.trans_isLittleO (sample_rpow_isLittleO_of_lt hn (by linarith : -(A+1) < -A))

end Paper
