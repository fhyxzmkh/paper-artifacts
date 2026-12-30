import Paper.Table1AccuracyBound
import Paper.Table1AliasWeightBridge
import Paper.Table1AliasPair65Rows
import Paper.Table1PackedFastProof

set_option autoImplicit false

namespace Paper

def table1PairLowerWord (d : Table2IntegerData) (i j : ℕ) : ℕ :=
  2^55 * Nat.fast_choose 33 i * Nat.fast_choose 32 j *
    d.densityNumerator (65-(i+j)) / (d.denominator*2^65)

/-- The two packed integer moments used by the pairwise accuracy proof. -/
def table1PairPackedObservation (c : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let z := packedTable1Power 1024 1025 55 57 1000
    (packedBlockRow 1024 1025 112 33 32 c false)
    (packedBlockRowFast 1024 1025 112 33 32 c true)
  (z%(2^112-1),packedBlockScoreNumerator 1024 1025 112 z)

private theorem table1PairwisePackedData {a b mass dot : ℕ} (c : ℕ → ℕ → ℕ)
    (ha : a = 33) (hb : b = 32)
    (h : table1PairPackedObservation c = (mass,dot)) :
    let z := packedTable1Power 1024 1025 55 57 1000
      (packedBlockRow 1024 (1024+1) (55+57) a b c false)
      (packedBlockRow 1024 (1024+1) (55+57) a b c true)
    (z%(2^(55+57)-1),packedBlockScoreNumerator 1024 (1024+1) (55+57) z) = (mass,dot) := by
  subst a
  subst b
  have hEq := packedBlockRowFast_eq_packedBlockRow (P := 1024) (Q := 1025) (a := 33) (b := 32)
    (by decide) (by decide) (by decide) 112 c true
  delta table1PairPackedObservation at h
  rw [hEq] at h
  exact h

private theorem table1PairwiseBlockWeight_nonneg (d : Table2IntegerData) {a b : ℕ}
    (z : Table1BlockCounts a b) : 0 ≤ table1BlockWeight d.columns a b d.density z := by
  rw [table1PairwiseBlockWeight_eq]
  positivity

theorem table1Pair65Budget1Sample1000_accuracy_of_packed_density (q : MaskLaw 65)
    (hf : ∀ u, q.density u = table1PairwiseData1.density (layerIndex u))
    {V W : Finset (Fin 65)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hV : V.card = 33) (hW : W.card = 32)
    (hPacked : table1PairPackedObservation (table1PairLowerWord table1PairwiseData1) =
      (36028797010583714,36029317691303318)) :
    (50000682989902/10^14 : ℝ) ≤ originalTable1Accuracy q 500 V W ∧
      originalTable1Accuracy q 500 V W ≤ (50000762189407/10^14 : ℝ) := by
  have hLower : ∀ z : Table1BlockCounts V.card W.card,
      (table1PairLowerWord table1PairwiseData1 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤
        table1BlockWeight 65 V.card W.card table1PairwiseData1.density z := by
    rw [hV,hW]
    intro z
    have h := table1PairwiseLowerWord_le table1PairwiseData1 (by decide) 55 z
    simp only [Nat.choose_eq_fast_choose] at h
    exact h
  have hAlias :
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData1.density)
        (fun z => z.1.val) (106221/100000) 500 512 +
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData1.density)
        (fun z => z.2.val) (21283/20000) 500 512 ≤ (395881222158/10^18 : ℝ) := by
    rw [hV,hW]
    exact table1Pair65Budget1Sample1000_aliasBoundPrecise _
      (table1PairwiseBlockWeight_nonneg table1PairwiseData1)
      (fun z => (table1PairwiseBlockWeight_eq table1PairwiseData1 z).le)
  have bound := table1Accuracy_packed (P := 1024) (p := 55) (l := 57)
    (n := 1000) (H := 512) (mass := 36028797010583714) (dot := 36029317691303318)
    q table1PairwiseData1.density hf hd hc (by decide) (by decide)
    (r₁ := 106221/100000) (r₂ := 21283/20000) (τ := 395881222158/10^18)
    (by norm_num) (by norm_num) (table1PairLowerWord table1PairwiseData1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hLower (table1PairwisePackedData (table1PairLowerWord table1PairwiseData1) hV hW hPacked) hAlias
  refine ⟨le_trans ?_ bound.1, le_trans bound.2 ?_⟩ <;> norm_num [max_def]


theorem table1Pair65Budget2Sample1000_accuracy_of_packed_density (q : MaskLaw 65)
    (hf : ∀ u, q.density u = table1PairwiseData2.density (layerIndex u))
    {V W : Finset (Fin 65)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hV : V.card = 33) (hW : W.card = 32)
    (hPacked : table1PairPackedObservation (table1PairLowerWord table1PairwiseData2) =
      (36028797010533183,36030560292946405)) :
    (50002411492029/10^14 : ℝ) ≤ originalTable1Accuracy q 500 V W ∧
      originalTable1Accuracy q 500 V W ≤ (50002482599806/10^14 : ℝ) := by
  have hLower : ∀ z : Table1BlockCounts V.card W.card,
      (table1PairLowerWord table1PairwiseData2 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤
        table1BlockWeight 65 V.card W.card table1PairwiseData2.density z := by
    rw [hV,hW]
    intro z
    have h := table1PairwiseLowerWord_le table1PairwiseData2 (by decide) 55 z
    simp only [Nat.choose_eq_fast_choose] at h
    exact h
  have hAlias :
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData2.density)
        (fun z => z.1.val) (21253/20000) 500 512 +
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData2.density)
        (fun z => z.2.val) (106461/100000) 500 512 ≤ (355421878144/10^18 : ℝ) := by
    rw [hV,hW]
    exact table1Pair65Budget2Sample1000_aliasBoundPrecise _
      (table1PairwiseBlockWeight_nonneg table1PairwiseData2)
      (fun z => (table1PairwiseBlockWeight_eq table1PairwiseData2 z).le)
  have bound := table1Accuracy_packed (P := 1024) (p := 55) (l := 57)
    (n := 1000) (H := 512) (mass := 36028797010533183) (dot := 36030560292946405)
    q table1PairwiseData2.density hf hd hc (by decide) (by decide)
    (r₁ := 21253/20000) (r₂ := 106461/100000) (τ := 355421878144/10^18)
    (by norm_num) (by norm_num) (table1PairLowerWord table1PairwiseData2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hLower (table1PairwisePackedData (table1PairLowerWord table1PairwiseData2) hV hW hPacked) hAlias
  refine ⟨le_trans ?_ bound.1, le_trans bound.2 ?_⟩ <;> norm_num [max_def]


theorem table1Pair65Budget4Sample1000_accuracy_of_packed_density (q : MaskLaw 65)
    (hf : ∀ u, q.density u = table1PairwiseData4.density (layerIndex u))
    {V W : Finset (Fin 65)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hV : V.card = 33) (hW : W.card = 32)
    (hPacked : table1PairPackedObservation (table1PairLowerWord table1PairwiseData4) =
      (36028797010135825,36036603905285967)) :
    (50010809950097/10^14 : ℝ) ≤ originalTable1Accuracy q 500 V W ∧
      originalTable1Accuracy q 500 V W ≤ (50010858536770/10^14 : ℝ) := by
  have hLower : ∀ z : Table1BlockCounts V.card W.card,
      (table1PairLowerWord table1PairwiseData4 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤
        table1BlockWeight 65 V.card W.card table1PairwiseData4.density z := by
    rw [hV,hW]
    intro z
    have h := table1PairwiseLowerWord_le table1PairwiseData4 (by decide) 55 z
    simp only [Nat.choose_eq_fast_choose] at h
    exact h
  have hAlias :
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData4.density)
        (fun z => z.1.val) (53213/50000) 500 512 +
      table1ChernoffBound (table1BlockWeight 65 V.card W.card table1PairwiseData4.density)
        (fun z => z.2.val) (53313/50000) 500 512 ≤ (242810844661/10^18 : ℝ) := by
    rw [hV,hW]
    exact table1Pair65Budget4Sample1000_aliasBoundPrecise _
      (table1PairwiseBlockWeight_nonneg table1PairwiseData4)
      (fun z => (table1PairwiseBlockWeight_eq table1PairwiseData4 z).le)
  have bound := table1Accuracy_packed (P := 1024) (p := 55) (l := 57)
    (n := 1000) (H := 512) (mass := 36028797010135825) (dot := 36036603905285967)
    q table1PairwiseData4.density hf hd hc (by decide) (by decide)
    (r₁ := 53213/50000) (r₂ := 53313/50000) (τ := 242810844661/10^18)
    (by norm_num) (by norm_num) (table1PairLowerWord table1PairwiseData4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hLower (table1PairwisePackedData (table1PairLowerWord table1PairwiseData4) hV hW hPacked) hAlias
  refine ⟨le_trans ?_ bound.1, le_trans bound.2 ?_⟩ <;> norm_num [max_def]

end Paper