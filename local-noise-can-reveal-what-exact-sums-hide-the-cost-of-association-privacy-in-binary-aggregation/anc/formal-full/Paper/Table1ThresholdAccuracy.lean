import Paper.Table1AccuracyBound
import Paper.Table1ThresholdLower

set_option autoImplicit false

namespace Paper

theorem table1ThresholdAccuracy_packed (d : Table1ThresholdWeights) {P p l n H mass dot : ℕ} [NeZero P]
    {R : ℝ} (hR : 1 ≤ R) (hLden : 0 < d.ratioLowerDenominator) (hUden : 0 < d.ratioUpperDenominator)
    (hL : 1 ≤ d.lowerRatio) (hLo : d.lowerRatio ≤ R) (hHi : R ≤ d.upperRatio)
    {V W : Finset (Fin d.dimension)} (hd : Disjoint V W) (hc : V ∪ W = Finset.univ)
    (hDim : V.card+W.card = d.dimension)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ P+1) {r₁ r₂ τ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hl : 0 < l) (hMul : (2^p)^2 < 2^(p+l)-1)
    (hMask : P*(P+1)*(2^l-1) < 2^(p+l)-1)
    (hSize : (P*(P+1))^2 < 2^(p+l)-1) (hQB : 2^p < 2^(p+l)-1)
    (hBudget : 2^p*(2*(P*(P+1))) < 2^(p+l)-1)
    (hData : let c := d.lowerWord p V.card W.card
      let z := (packedTable1Power P (P+1) p l n
        (packedBlockRow P (P+1) (p+l) V.card W.card c false)
        (packedBlockRow P (P+1) (p+l) V.card W.card c true));
      (z%(2^(p+l)-1),packedBlockScoreNumerator P (P+1) (p+l) z) = (mass,dot))
    (hAlias :
      let weight := (table1BlockWeight d.dimension V.card W.card (table1ThresholdDensity d.dimension R d.cutoffCount))
      table1ChernoffBound weight (fun z => z.1.val) r₁ (n/2) H +
        table1ChernoffBound weight (fun z => z.2.val) r₂ (n/2) H ≤ τ) :
    let lo := (dot : ℝ)/(2*(2 : ℝ)^p)
    let hi := lo + (1-(mass : ℝ)/(2 : ℝ)^p)
    let accuracy := originalTable1Accuracy
      (integerThresholdMask d.dimension R hR d.cutoffCount) (n/2) V W
    max lo (1-hi)-τ ≤ accuracy ∧ accuracy ≤ max hi (1-lo)+τ := by
  exact table1Accuracy_packed _ _ (table1ThresholdDensity_eq hR d.cutoffCount) hd hc hP hQ hr₁ hr₂
    (d.lowerWord p V.card W.card) hl hMul hMask hSize hQB hBudget
    (table1ThresholdLowerWord_le d hDim hLden hUden hL hLo hHi p) hData hAlias

end Paper

