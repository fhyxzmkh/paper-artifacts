import Paper.Table1PairwiseAccuracyCore
import Paper.Table1AccuracyBlocks
import Paper.Table1PackedPair65Budget2Sample1000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast
  packedBlockScoreNumerator originalTable1Accuracy

theorem table1Pair65Budget2Sample1000_accuracy_of_density (q : MaskLaw 65)
    (hf : ∀ u, q.density u = table1PairwiseData2.density (layerIndex u))
    {V W : Finset (Fin 65)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hV : V.card = 33) (hW : W.card = 32) :
    (50002411492029/10^14 : ℝ) ≤ originalTable1Accuracy q 500 V W ∧
      originalTable1Accuracy q 500 V W ≤ (50002482599806/10^14 : ℝ) := by
  let c : ℕ → ℕ → ℕ := fun i j => 2^55 * Nat.fast_choose 33 i * Nat.fast_choose 32 j *
    table1PairwiseData2.densityNumerator (65-(i+j)) / (table1PairwiseData2.denominator*2^65)
  have hRaw : table1PairPackedObservation c = (36028797010533183,36030560292946405) := by
    delta table1PairPackedObservation
    dsimp only [c]
    simpa only [table1Pair65Budget2Sample1000Packed] using
      table1Pair65Budget2Sample1000_packedData
  have hCoeff : c = table1PairLowerWord table1PairwiseData2 := rfl
  exact table1Pair65Budget2Sample1000_accuracy_of_packed_density q hf hd hc hV hW
    ((congrArg table1PairPackedObservation hCoeff).symm.trans hRaw)

theorem table1Pair65Budget2Sample1000_accuracy
    {V W : Finset (Fin 65)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hV : V.card = 33) (hW : W.card = 32) :
    ∃ q : MaskLaw 65,
      (∀ u, q.density u = table1PairwiseData2.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 65), I.card ≤ 2 → q.moment I = table1PairwiseData2.gain^I.card) ∧
      PureLDP q.channel 2 ∧ Calibrated q.channel (fun _ => table1PairwiseData2.gain) ∧
      (50002411492029/10^14 : ℝ) ≤ originalTable1Accuracy q 500 V W ∧
      originalTable1Accuracy q 500 V W ≤ (50002482599806/10^14 : ℝ) := by
  obtain ⟨q,hf,hm,hldp,hcal⟩ := table1Pairwise65_budget2
  exact ⟨q,hf,hm,hldp,hcal,table1Pair65Budget2Sample1000_accuracy_of_density q hf hd hc hV hW⟩

/-- The block-test accuracy rounds to the displayed 50.0 percent. -/
theorem table1Pair65Budget2Sample1000_display (q : MaskLaw 65)
    (hf : ∀ u, q.density u = table1PairwiseData2.density (layerIndex u)) :
    originalTable1Accuracy q 500 (table1TypicalLeft 65) (table1TypicalRight 65) ∈
      Set.Ioo (4995/10^4 : ℝ) (5005/10^4 : ℝ) := by
  have h := table1Pair65Budget2Sample1000_accuracy_of_density q hf
    (table1TypicalBlocks_disjoint 65) (table1TypicalBlocks_cover 65)
    (table1TypicalLeft_card 65) (table1TypicalRight_card 65)
  have hRound (x : ℝ) (hx : (50002411492029/10^14 : ℝ) ≤ x ∧ x ≤ 50002482599806/10^14) :
      x ∈ Set.Ioo (4995/10^4 : ℝ) (5005/10^4 : ℝ) := by
    have hLo : (4995/10^4 : ℝ) < 50002411492029/10^14 := by norm_num
    have hHi : (50002482599806/10^14 : ℝ) < 5005/10^4 := by norm_num
    exact ⟨hLo.trans_le hx.1, hx.2.trans_lt hHi⟩
  exact hRound (originalTable1Accuracy q 500 (table1TypicalLeft 65) (table1TypicalRight 65)) h

end Paper