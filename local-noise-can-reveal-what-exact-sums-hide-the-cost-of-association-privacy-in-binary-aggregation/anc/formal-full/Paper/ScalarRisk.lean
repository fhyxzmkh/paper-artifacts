import Paper.ScalarRisk.Binomial
import Paper.ScalarRisk.Variance
import Paper.Decision
import Paper.ScalarRisk.Mask

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {n T : ℕ}

/-- A general calibrated channel gives the same scalar experiment in each coordinate. -/
theorem coordinateRisk_calibrated_eq_max (hT : 0 < T) {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) : coordinateRisk n Q = ⨆ t, Rn n (μ t) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hnear (t : Fin T) : ∃ d : Fin (n + 1) → ℝ,
        worstError (scalarMass n (μ t)) (scalarTarget n) d < Rn n (μ t) + ε :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (Rn n (μ t)) hε)
    choose d hd using hnear
    change (⨅ e : CoordinateDecoder n T, worstLoss Q (coordinateAsJoint e)) ≤ _
    apply (ciInf_le (worstLoss_range_bddBelow Q (@coordinateAsJoint n T)) d).trans
    apply worstLoss_le
    intro t x
    change loss Q x t (fun k => d t (k t)) ≤ _
    rw [column_loss_eq_scalar h]
    exact (squaredError_le_worstError _ _ _ _).trans ((hd t).le.trans
      (add_le_add (le_ciSup (f := fun s : Fin T => Rn n (μ s)) (Set.finite_range _).bddAbove t) le_rfl))
  · change _ ≤ ⨅ e : CoordinateDecoder n T, worstLoss Q (coordinateAsJoint e)
    apply le_ciInf
    intro d
    apply ciSup_le
    intro t
    have hm := minimax_le (scalarMass n (μ t)) (scalarTarget n)
      (fun r k => countMass_nonneg (calibrated_gain_mem_Icc h t) (representative r) k) (d t)
    change Rn n (μ t) ≤ worstError (scalarMass n (μ t)) (scalarTarget n) (d t) at hm
    rw [← worst_column_loss_eq_scalar h] at hm
    exact hm.trans (le_ciSup (f := fun s => ⨆ x : Matrix n T,
      loss Q x s (coordinateAsJoint d s)) (Set.finite_range _).bddAbove t)

/-- Under input-independent masking, allowing all count coordinates does not reduce minimax risk. -/
theorem jointRisk_mask_eq_max (hT : 0 < T) {q : MaskLaw T} {μ : Fin T → ℝ}
    (h : Calibrated q.channel μ) : jointRisk n q.channel = ⨆ t, Rn n (μ t) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  apply le_antisymm
  · exact (jointRisk_le_coordinateRisk n q.channel).trans (coordinateRisk_calibrated_eq_max (n := n) hT h).le
  · change _ ≤ ⨅ d : JointDecoder n T, worstLoss q.channel d
    apply le_ciInf
    intro d
    apply ciSup_le
    intro t
    exact (mask_one_coordinate_lower h t (d t)).trans (le_ciSup
      (f := fun s => ⨆ x : Matrix n T, loss q.channel x s (d s)) (Set.finite_range _).bddAbove t)

theorem max_scalar_risk_eq_min_gain (hT : 0 < T) {μ : Fin T → ℝ}
    (h : ∀ t, μ t ∈ Set.Icc (0 : ℝ) 1) :
    (⨆ t, Rn n (μ t)) = Rn n (⨅ t, μ t) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  have hmin (t : Fin T) : μ t₀ ≤ μ t := ht₀ t (Finset.mem_univ t)
  rw [le_antisymm (ciInf_le (Set.finite_range _).bddBelow t₀) (le_ciInf hmin)]
  exact le_antisymm
    (ciSup_le fun t => Rn_monotone (h t₀).1 (hmin t) (h t).2)
    (le_ciSup (f := fun t : Fin T => Rn n (μ t)) (Set.finite_range _).bddAbove t₀)

theorem coordinateRisk_calibrated_eq_Rn_min (hT : 0 < T) {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) : coordinateRisk n Q = Rn n (⨅ t, μ t) :=
  (coordinateRisk_calibrated_eq_max hT h).trans
    (max_scalar_risk_eq_min_gain hT (calibrated_gain_mem_Icc h))

theorem jointRisk_mask_eq_Rn_min (hT : 0 < T) {q : MaskLaw T} {μ : Fin T → ℝ}
    (h : Calibrated q.channel μ) : jointRisk n q.channel = Rn n (⨅ t, μ t) :=
  (jointRisk_mask_eq_max hT h).trans (max_scalar_risk_eq_min_gain hT (calibrated_gain_mem_Icc h))

end Paper.ScalarRisk
