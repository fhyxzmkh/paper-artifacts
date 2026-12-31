import V8Math.ScreenRawCandidates
import V8Math.ScreenStableRelabel

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem rawEligible_meas (i : Fin c.pairs) : Measurable (fun z => c.rawEligible z i) := by
  have hL : Measurable (fun z : Fin c.pairs → ℝ×ℝ => (z i).1) := measurable_fst.comp (measurable_pi_apply i)
  have hR : Measurable (fun z : Fin c.pairs → ℝ×ℝ => (z i).2) := measurable_snd.comp (measurable_pi_apply i)
  have hA : Measurable (fun z : Fin c.pairs → ℝ×ℝ => |(z i).1-(z i).2|) :=
    continuous_abs.measurable.comp (hL.sub hR)
  change Measurable (fun z : Fin c.pairs → ℝ×ℝ => decide (c.threshold < |(z i).1-(z i).2|))
  have hF : (fun z : Fin c.pairs → ℝ×ℝ => decide (c.threshold < |(z i).1-(z i).2|)) =
      (fun z => if c.threshold < |(z i).1-(z i).2| then true else false) := by
    funext z
    split_ifs with hz <;> simp [hz]
  rw [hF]
  exact Measurable.ite (measurableSet_lt measurable_const hA) measurable_const measurable_const

theorem rawSideKey_meas (upper : Bool) (i : Fin c.pairs) : Measurable (fun z => c.rawSideKey upper z i) := by
  have hL : Measurable (fun z : Fin c.pairs → ℝ×ℝ => (z i).1) := measurable_fst.comp (measurable_pi_apply i)
  have hR : Measurable (fun z : Fin c.pairs → ℝ×ℝ => (z i).2) := measurable_snd.comp (measurable_pi_apply i)
  cases upper
  · exact hL.min hR
  · exact (hL.max hR).neg

theorem rawSortKey_meas (upper : Bool) (i : Fin c.pairs) : Measurable (fun z => c.rawSortKey upper z i) := by
  have h : Measurable (fun z : Fin c.pairs → ℝ×ℝ => ∑ j : Fin c.pairs, |c.rawSideKey upper z j|) :=
    Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (c.rawSideKey_meas upper j)
  exact Measurable.ite (measurableSet_eq_fun (c.rawEligible_meas i) measurable_const)
    (c.rawSideKey_meas upper i) (h.const_add 1)

theorem rawSortElig_iff (upper : Bool) (z : Fin c.pairs → ℝ×ℝ) (i : Fin c.pairs) :
    c.rawEligible z (Tuple.sort (c.rawSortKey upper z) i) = true ↔ i.val < slotCount (c.rawEligible z) := by
  let key := c.rawSortKey upper z
  let σ := Tuple.sort key
  let elig (j : Fin c.pairs) := c.rawEligible z (σ j) = true
  have hm (i j : Fin c.pairs) (hij : i ≤ j) (hj : elig j) : elig i := by
    by_contra hi
    have hi' : c.rawEligible z (σ i) = false := Bool.eq_false_of_not_eq_true hi
    exact (not_lt_of_ge (Tuple.monotone_sort key hij)) (c.rawSortKey_eligible_lt upper z hj hi')
  have he := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) elig (fun p q => hm q p)
  have hCount : (Finset.univ.filter elig).card = slotCount (c.rawEligible z) := by
    unfold slotCount
    rw [Fintype.card_subtype,Finset.card_filter,Finset.card_filter,
      ← Equiv.sum_comp σ (fun j => if c.rawEligible z j = true then (1:ℕ) else 0)]
  rw [hCount] at he
  exact he.symm

theorem rawCandidate_at_eligible (upper : Bool) (z : Fin c.pairs → ℝ×ℝ) (i : Fin c.pairs)
    (hi : i.val < slotCount (c.rawEligible z)) :
    let q := z (Tuple.sort (c.rawSortKey upper z) i)
    c.rawCandidate upper z i.val = if upper then max q.1 q.2 else min q.1 q.2 := by
  have hE := (c.rawSortElig_iff upper z i).mpr hi
  cases upper <;> simp only [rawCandidate,dite_eq_left i.isLt,Ranks.order,rawSortKey,hE,
    ite_true,rawSideKey,Bool.false_eq_true,ite_false,neg_neg]

theorem rawCenteredScore_antitone (upper : Bool) (z : Fin c.pairs → ℝ×ℝ) (center : ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < c.pairs) :
    (if upper then c.rawCandidate upper z j-center else center-c.rawCandidate upper z j) ≤
      (if upper then c.rawCandidate upper z i-center else center-c.rawCandidate upper z i) := by
  have hi : i < c.pairs := hij.trans_lt hj
  have h := Ranks.order_mono (c.rawSortKey upper z)
    (show (⟨i,hi⟩:Fin c.pairs) ≤ ⟨j,hj⟩ from hij)
  cases upper
  · simp only [Bool.false_eq_true,ite_false,rawCandidate,dite_eq_left hi,dite_eq_left hj]
    exact sub_le_sub_left h _
  · simp only [ite_true,rawCandidate,dite_eq_left hi,dite_eq_left hj]
    exact sub_le_sub_right (neg_le_neg h) _

theorem rawRestoredMarkInputs_law (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) :
    let W := (copies P r).prod uniformCoin
    MeasurePreserving (fun (z : (Fin c.pairs → ℝ×ℝ) × (Fin c.pairs → ScreenGrid.MarkBlock r) ×
        (Fin c.pairs → ScreenGrid.MarkBlock r)) i =>
      (z.1 i,ScreenGrid.undoStableSort (c.rawSortKey true) (z.1,z.2.1) i,
        ScreenGrid.undoStableSort (c.rawSortKey false) (z.1,z.2.2) i))
      ((Measure.pi (fun _ : Fin c.pairs => P.prod P)).prod
        ((Measure.pi (fun _ : Fin c.pairs => W)).prod (Measure.pi (fun _ : Fin c.pairs => W))))
      (Measure.pi (fun _ : Fin c.pairs => ScreenGrid.markedPairInput P r)) :=
  ScreenGrid.restoredMarkInputs_law (c.rawSortKey_meas true) (c.rawSortKey_meas false) (P.prod P)
    ((copies P r).prod uniformCoin) ((copies P r).prod uniformCoin)

end
end V8.RealModel.ScreenReadPlan
