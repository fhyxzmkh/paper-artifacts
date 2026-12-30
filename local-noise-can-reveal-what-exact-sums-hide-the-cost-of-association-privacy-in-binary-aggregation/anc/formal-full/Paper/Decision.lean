import Paper.Experiment

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem loss_nonneg (Q : Channel T) (x : Matrix n T) (t : Fin T) (d : Counts n T → ℝ) :
    0 ≤ loss Q x t d :=
  Finset.sum_nonneg fun k _ => mul_nonneg (releaseMass_nonneg Q x k) (sq_nonneg _)

noncomputable def worstLoss (Q : Channel T) (d : JointDecoder n T) : ℝ :=
  ⨆ t : Fin T, ⨆ x : Matrix n T, loss Q x t (d t)

theorem loss_le_worstLoss (Q : Channel T) (d : JointDecoder n T)
    (x : Matrix n T) (t : Fin T) : loss Q x t (d t) ≤ worstLoss Q d := by
  have hx := le_ciSup (f := fun y : Matrix n T => loss Q y t (d t)) (Set.finite_range _).bddAbove x
  have ht := le_ciSup (f := fun s : Fin T => ⨆ y : Matrix n T, loss Q y s (d s))
    (Set.finite_range _).bddAbove t
  exact hx.trans ht

theorem worstLoss_le [Nonempty (Fin T)] (Q : Channel T) (d : JointDecoder n T) (b : ℝ)
    (h : ∀ t x, loss Q x t (d t) ≤ b) : worstLoss Q d ≤ b := by
  exact ciSup_le fun t => ciSup_le (h t)

theorem worstLoss_nonneg [Nonempty (Fin T)] (Q : Channel T) (d : JointDecoder n T) :
    0 ≤ worstLoss Q d := by
  let t : Fin T := Classical.choice inferInstance
  let x : Matrix n T := fun _ _ => false
  exact (loss_nonneg Q x t (d t)).trans (loss_le_worstLoss Q d x t)

theorem worstLoss_range_bddBelow [Nonempty (Fin T)] {ι : Type*} (Q : Channel T)
    (d : ι → JointDecoder n T) : BddBelow (Set.range (fun a => worstLoss Q (d a))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact worstLoss_nonneg Q (d a)

def coordinateAsJoint (d : CoordinateDecoder n T) : JointDecoder n T :=
  fun t k => d t (k t)

theorem jointRisk_nonneg [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    0 ≤ jointRisk n Q :=
  le_ciInf (fun d : JointDecoder n T => worstLoss_nonneg Q d)

theorem coordinateRisk_nonneg [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    0 ≤ coordinateRisk n Q :=
  le_ciInf (fun d : CoordinateDecoder n T => worstLoss_nonneg Q (coordinateAsJoint d))

theorem jointRisk_le_coordinateRisk [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    jointRisk n Q ≤ coordinateRisk n Q := by
  apply le_ciInf
  intro d
  exact ciInf_le (worstLoss_range_bddBelow Q (id : JointDecoder n T → JointDecoder n T))
    (coordinateAsJoint d)

noncomputable def decoderWorstLoss {α : Type*} [Nonempty α] (Q : Channel T)
    (coerceDecision : (Fin T → α → ℝ) → JointDecoder n T)
    (d : Fin T → α → Set.Icc (0 : ℝ) 1) : ℝ :=
  worstLoss Q (coerceDecision (fun t a => (d t a : ℝ)))

private theorem iInf_eq_iInf_clipped [Nonempty (Fin T)] {α : Type*} [Nonempty α] (Q : Channel T)
    (toJoint : (Fin T → α → ℝ) → JointDecoder n T)
    (hclip : ∀ d t k, toJoint (fun t a => clip (d t a)) t k = clip (toJoint d t k)) :
    (⨅ d, worstLoss Q (toJoint d)) = ⨅ d, decoderWorstLoss Q toJoint d := by
  let : Nonempty (Fin T → α → Set.Icc (0 : ℝ) 1) := ⟨fun _ _ => ⟨0, by norm_num⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro d
    exact ciInf_le (worstLoss_range_bddBelow Q toJoint) (fun t a => (d t a : ℝ))
  · apply le_ciInf
    intro d
    let d' : Fin T → α → Set.Icc (0 : ℝ) 1 := fun t a => ⟨clip (d t a), clip_mem_Icc (d t a)⟩
    refine (ciInf_le (worstLoss_range_bddBelow Q
      (fun d : Fin T → α → Set.Icc (0 : ℝ) 1 => toJoint (fun t a => (d t a : ℝ)))) d').trans ?_
    apply worstLoss_le
    intro t x
    have hc : toJoint (fun t a => (d' t a : ℝ)) t = fun k => clip (toJoint d t k) :=
      funext (hclip d t)
    rw [hc]
    exact (loss_clipped_le Q x t (toJoint d t)).trans (loss_le_worstLoss Q (toJoint d) x t)

theorem jointRisk_eq_clipped [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    jointRisk n Q = ⨅ d, decoderWorstLoss Q (id : JointDecoder n T → JointDecoder n T) d :=
  iInf_eq_iInf_clipped Q id (fun _ _ _ => rfl)

theorem coordinateRisk_eq_clipped [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    coordinateRisk n Q = ⨅ d, decoderWorstLoss Q (@coordinateAsJoint n T) d :=
  iInf_eq_iInf_clipped Q coordinateAsJoint (fun _ _ _ => rfl)

theorem jointRisk_le_one_quarter [Nonempty (Fin T)] (n : ℕ) (Q : Channel T) :
    jointRisk n Q ≤ 1 / 4 := by
  let d : JointDecoder n T := fun _ _ => 1 / 2
  refine (ciInf_le (worstLoss_range_bddBelow Q (id : JointDecoder n T → JointDecoder n T)) d).trans ?_
  apply worstLoss_le
  intro t x
  unfold loss expect
  calc
    ∑ k, releaseMass Q x k * (d t k - fractionPos x t) ^ 2 ≤
        ∑ k, releaseMass Q x k * (1 / 4) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (releaseMass_nonneg Q x k)
      change (1 / 2 - fractionPos x t) ^ 2 ≤ 1 / 4
      have hf : |1 / 2 - fractionPos x t| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [fractionPos_le_one x t], by linarith [fractionPos_nonneg x t]⟩
      have h := sq_le_sq.mpr (show |1 / 2 - fractionPos x t| ≤ |(1 : ℝ) / 2| by simpa using hf)
      norm_num at h ⊢
      ring_nf at h ⊢
      exact h
    _ = 1 / 4 := by rw [← Finset.sum_mul, releaseMass_sum, one_mul]

theorem admissibleCoordinateRisk_bddBelow [Nonempty (Fin T)] (n : ℕ) (ε δ : ℝ) :
    BddBelow (coordinateRisk n '' admissibleChannels n T ε δ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact coordinateRisk_nonneg n Q

theorem admissibleRegularJointRisk_bddBelow [Nonempty (Fin T)] (n : ℕ) (ε δ γ B : ℝ) :
    BddBelow (jointRisk n '' admissibleRegularChannels n T ε δ γ B) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact jointRisk_nonneg n Q

end Paper