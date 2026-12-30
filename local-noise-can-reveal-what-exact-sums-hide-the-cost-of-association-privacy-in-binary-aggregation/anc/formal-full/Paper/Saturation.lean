import Paper.IrregularLimit
import Paper.FeedbackProduct
import Paper.Classes
import Paper.Targets

set_option autoImplicit false

open Filter

namespace Paper

variable {n T : ℕ}

theorem coordinateRisk_le_one_quarter [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    coordinateRisk n Q ≤ 1 / 4 := by
  let d : CoordinateDecoder n T := fun _ _ => 1 / 2
  have hInf : coordinateRisk n Q ≤ worstLoss Q (coordinateAsJoint d) :=
    ciInf_le (worstLoss_range_bddBelow Q (@coordinateAsJoint n T)) d
  refine hInf.trans (worstLoss_le _ _ _ ?_)
  intro t x
  have hdist : |1 / 2 - fractionPos x t| ≤ |(1 : ℝ) / 2| := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact abs_le.mpr ⟨by linarith [fractionPos_le_one x t], by linarith [fractionPos_nonneg x t]⟩
  have hsq : (1 / 2 - fractionPos x t) ^ 2 ≤ 1 / 4 := by
    have h := sq_le_sq.mpr hdist
    norm_num at h ⊢
    exact h
  change ∑ k, releaseMass Q x k * (1 / 2 - fractionPos x t) ^ 2 ≤ 1 / 4
  calc
    _ ≤ ∑ k, releaseMass Q x k * (1 / 4) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left hsq (releaseMass_nonneg Q x k)
    _ = _ := by rw [← Finset.sum_mul, releaseMass_sum, one_mul]

theorem saturation_risk_limit {n T : ℕ → ℕ} (Q : ∀ j, Channel (T j)) {ε : ℝ}
    (hQ : ∀ j, PureLDP (Q j) ε) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hratio : Tendsto (aspectRatio n T) atTop atTop) (mode : DecoderMode) :
    Tendsto (fun j => mode.risk (n j) (Q j)) atTop (nhds (1 / 4 : ℝ)) := by
  have hinv : Tendsto (fun j => (n j : ℝ) / (T j : ℝ)) atTop (nhds 0) := by
    have hi : Tendsto (fun j => (aspectRatio n T j)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hratio
    simpa only [aspectRatio, inv_div] using hi
  have hJoint := jointRisk_tendsto_quarter_of_inverse_ratio_zero Q hQ hn hT hinv
  cases mode
  · exact hJoint
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hJoint tendsto_const_nhds ?_ ?_
    · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with j hj
      let _ : Nonempty (Fin (T j)) := ⟨⟨0, hj⟩⟩
      exact jointRisk_le_coordinateRisk (n j) (Q j)
    · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with j hj
      let _ : Nonempty (Fin (T j)) := ⟨⟨0, hj⟩⟩
      exact coordinateRisk_le_one_quarter (n j) (Q j)

theorem sharpSaturation_mask_attains {n T : ℕ → ℕ} (k : ℕ) (hk : 1 ≤ k) {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) (hTpos : ∀ j, 0 < T j)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hratio : Tendsto (aspectRatio n T) atTop atTop) (mode : DecoderMode) :
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      Tendsto (fun j => mode.risk (n j) (q j).channel) atTop (nhds (1 / 4 : ℝ)) := by
  let q (j : ℕ) := equalGainMask hε (hTpos j)
  have hq (j : ℕ) : PureLDP (q j).channel ε ∧ D (q j).channel (n j) = 0 :=
    equalGainMask_exact_private hε (hTpos j)
  have hfb (j : ℕ) : Dfb (q j) (n j) = 0 := equalGainMask_Dfb_eq_zero hε (hTpos j)
  refine ⟨q, ?_, ?_, ?_, saturation_risk_limit (fun j => (q j).channel) (fun j => (hq j).1)
    hn hT hratio mode⟩
  · intro j
    refine ⟨(hq j).1, ⟨_, equalGainMask_calibrated hε (hTpos j)⟩, ?_⟩
    cases mode
    · exact (q j).channel_regular hγ hB
    · trivial
  · unfold StaticOrderTarget
    by_cases h : k = 1
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      simp only [funext fun j => (hq j).2]
      exact Asymptotics.isLittleO_zero _ _
  · intro _
    simp only [funext hfb]
    exact Asymptotics.isBigO_zero _ _

end Paper