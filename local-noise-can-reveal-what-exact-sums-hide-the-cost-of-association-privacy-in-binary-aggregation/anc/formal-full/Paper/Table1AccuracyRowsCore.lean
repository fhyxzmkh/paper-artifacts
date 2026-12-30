import Paper.Table1AccuracyBlocks
import Paper.Table1HalfCubeThreshold
import Paper.Table1PackedFastProof
import Paper.Table1ThresholdAccuracy

set_option autoImplicit false

namespace Paper

theorem table1TypicalThresholdAccuracy_packed (d : Table1ThresholdWeights) (k : ℕ)
    {P Q p l w n H a b mass dot : ℕ} (packed : ℕ)
    (reverseRow : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool → ℕ)
    (hQeq : Q = P+1) (hw : w = p+l)
    (ha : a = (d.dimension+1)/2) (hb : b = d.dimension/2) (hP₀ : 0 < P)
    (hLden : 0 < d.ratioLowerDenominator) (hUden : 0 < d.ratioUpperDenominator)
    (hL : 1 ≤ d.lowerRatio) (hLo : d.lowerRatio ≤ Real.exp (k : ℝ))
    (hHi : Real.exp (k : ℝ) ≤ d.upperRatio)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ P+1) {r₁ r₂ τ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hl : 0 < l) (hMul : (2^p)^2 < 2^(p+l)-1)
    (hMask : P*(P+1)*(2^l-1) < 2^(p+l)-1)
    (hSize : (P*(P+1))^2 < 2^(p+l)-1) (hQB : 2^p < 2^(p+l)-1)
    (hBudget : 2^p*(2*(P*(P+1))) < 2^(p+l)-1)
    (hReverse : ∀ c, reverseRow P Q w a b c true = packedBlockRow P Q w a b c true)
    (hPacked :
      let c := d.lowerWord p a b
      packed = packedTable1Power P Q p l n
        (packedBlockRow P Q w a b c false) (reverseRow P Q w a b c true))
    (hData : (packed%(2^w-1),packedBlockScoreNumerator P Q w packed) = (mass,dot))
    (hAlias :
      let weight := table1BlockWeight d.dimension a b
        (table1ThresholdDensity d.dimension (Real.exp (k : ℝ)) d.cutoffCount);
      table1ChernoffBound weight (fun z => z.1.val) r₁ (n/2) H +
        table1ChernoffBound weight (fun z => z.2.val) r₂ (n/2) H ≤ τ) :
    let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
    let hi := lo+(1-(mass : ℝ)/(2 : ℝ)^p)
    let accuracy := originalTable1Accuracy
      (integerThresholdMask d.dimension (Real.exp (k : ℝ))
        (Real.one_le_exp_iff.2 (Nat.cast_nonneg k)) d.cutoffCount) (n/2)
      (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
    max lo (1-hi)-τ ≤ accuracy ∧ accuracy ≤ max hi (1-lo)+τ := by
  subst Q w a b
  let _ : NeZero P := ⟨hP₀.ne'⟩
  have hDim : (table1TypicalLeft d.dimension).card+(table1TypicalRight d.dimension).card =
      d.dimension := by
    rw [table1TypicalLeft_card,table1TypicalRight_card]
    omega
  refine table1ThresholdAccuracy_packed d (P := P) (n := n)
    (Real.one_le_exp_iff.2 (Nat.cast_nonneg k)) hLden hUden hL hLo hHi
    (table1TypicalBlocks_disjoint _) (table1TypicalBlocks_cover _) hDim hP hQ hr₁ hr₂
    hl hMul hMask hSize hQB hBudget ?_ ?_
  · simp only [table1TypicalLeft_card,table1TypicalRight_card]
    let a := (d.dimension+1)/2
    let b := d.dimension/2
    let c := d.lowerWord p a b
    have he :
        packed = packedTable1Power P (P+1) p l n
          (packedBlockRow P (P+1) (p+l) a b c false)
          (packedBlockRow P (P+1) (p+l) a b c true) :=
      hPacked.trans (congrArg (packedTable1Power P (P+1) p l n
        (packedBlockRow P (P+1) (p+l) a b c false)) (hReverse c))
    exact (congrArg (fun z => (z%(2^(p+l)-1),packedBlockScoreNumerator P (P+1) (p+l) z)) he).symm.trans hData
  · have ha := table1TypicalLeft_card d.dimension
    have hb := table1TypicalRight_card d.dimension
    generalize (table1TypicalLeft d.dimension).card = a at ha ⊢
    generalize (table1TypicalRight d.dimension).card = b at hb ⊢
    subst a
    subst b
    exact hAlias

def table1ThresholdPackedObservation (P Q w a b : ℕ) (power : ℕ → ℕ → ℕ)
    (reverseRow : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool → ℕ)
    (c : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let z := power (packedBlockRow P Q w a b c false) (reverseRow P Q w a b c true)
  (z%(2^w-1),packedBlockScoreNumerator P Q w z)

theorem table1TypicalThresholdAccuracy_observation (d : Table1ThresholdWeights) (k : ℕ)
    {P Q p l w n H a b mass dot : ℕ} (power : ℕ → ℕ → ℕ)
    (reverseRow : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool → ℕ)
    (hQeq : Q = P+1) (hw : w = p+l)
    (ha : a = (d.dimension+1)/2) (hb : b = d.dimension/2) (hP₀ : 0 < P)
    (hLden : 0 < d.ratioLowerDenominator) (hUden : 0 < d.ratioUpperDenominator)
    (hL : 1 ≤ d.lowerRatio) (hLo : d.lowerRatio ≤ Real.exp (k : ℝ))
    (hHi : Real.exp (k : ℝ) ≤ d.upperRatio)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ P+1) {r₁ r₂ τ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hl : 0 < l) (hMul : (2^p)^2 < 2^(p+l)-1)
    (hMask : P*(P+1)*(2^l-1) < 2^(p+l)-1)
    (hSize : (P*(P+1))^2 < 2^(p+l)-1) (hQB : 2^p < 2^(p+l)-1)
    (hBudget : 2^p*(2*(P*(P+1))) < 2^(p+l)-1)
    (hReverse : ∀ c, reverseRow P Q w a b c true = packedBlockRow P Q w a b c true)
    (hPower : ∀ x y, power x y = packedTable1Power P Q p l n x y)
    (hData : table1ThresholdPackedObservation P Q w a b power reverseRow (d.lowerWord p a b) =
      (mass,dot))
    (hAlias :
      let weight := table1BlockWeight d.dimension a b
        (table1ThresholdDensity d.dimension (Real.exp (k : ℝ)) d.cutoffCount);
      table1ChernoffBound weight (fun z => z.1.val) r₁ (n/2) H +
        table1ChernoffBound weight (fun z => z.2.val) r₂ (n/2) H ≤ τ) :
    let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
    let hi := lo+(1-(mass : ℝ)/(2 : ℝ)^p)
    let accuracy := originalTable1Accuracy
      (integerThresholdMask d.dimension (Real.exp (k : ℝ))
        (Real.one_le_exp_iff.2 (Nat.cast_nonneg k)) d.cutoffCount) (n/2)
      (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
    max lo (1-hi)-τ ≤ accuracy ∧ accuracy ≤ max hi (1-lo)+τ := by
  let c := d.lowerWord p a b
  let row := packedBlockRow P Q w a b c false
  let reversed := reverseRow P Q w a b c true
  exact table1TypicalThresholdAccuracy_packed d k (power row reversed) reverseRow
    hQeq hw ha hb hP₀ hLden hUden hL hLo hHi hP hQ hr₁ hr₂ hl hMul hMask hSize hQB hBudget
    hReverse (hPower row reversed) hData hAlias

theorem table1TypicalHalfCube_rounded (d : Table1ThresholdWeights)
    {k m p mass dot : ℕ} {lower upper τ : ℝ} (hT : Odd d.dimension)
    (hCut : d.cutoffCount = d.dimension/2+1)
    (hBounds :
      let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
      let hi := lo+(1-(mass : ℝ)/(2 : ℝ)^p)
      let accuracy := originalTable1Accuracy
        (integerThresholdMask d.dimension (Real.exp (k : ℝ))
          (Real.one_le_exp_iff.2 (Nat.cast_nonneg k)) d.cutoffCount) m
        (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
      max lo (1-hi)-τ ≤ accuracy ∧ accuracy ≤ max hi (1-lo)+τ)
    (hLower :
      let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
      let hi := lo+(1-(mass : ℝ)/(2 : ℝ)^p)
      lower < max lo (1-hi)-τ)
    (hUpper :
      let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
      let hi := lo+(1-(mass : ℝ)/(2 : ℝ)^p)
      max hi (1-lo)+τ < upper) :
    let accuracy := originalTable1Accuracy (halfCubeMask (ε := (k : ℝ)) (Nat.cast_nonneg k) hT) m
      (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
    lower < accuracy ∧ accuracy < upper := by
  dsimp only
  rw [halfCubeMask_eq_integerThresholdMask, ← hCut]
  exact ⟨hLower.trans_le hBounds.1,hBounds.2.trans_lt hUpper⟩

end Paper
