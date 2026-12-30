import Paper.Table1AliasArithmetic
import Paper.Table1Threshold17FirstData
import Paper.Table1AliasThreshold17Integer

set_option autoImplicit false

namespace Paper

/-- Put each certified upper row probability on a common denominator. -/
def Table1ThresholdWeights.aliasUpperNumerator (d : Table1ThresholdWeights) (a b i j : ℕ) : ℕ :=
  a.choose i * b.choose j * d.ratioLowerDenominator *
    (if d.cutoffCount ≤ i+j then d.ratioUpperNumerator else d.ratioUpperDenominator)

def Table1ThresholdWeights.aliasUpperDenominator (d : Table1ThresholdWeights) : ℕ :=
  d.ratioUpperDenominator *
    ((2^d.dimension-d.highCount)*d.ratioLowerDenominator + d.highCount*d.ratioLowerNumerator)

noncomputable def Table1ThresholdWeights.aliasUpperMass
    (d : Table1ThresholdWeights) (a b i j : ℕ) : ℝ :=
  (d.aliasUpperNumerator a b i j : ℝ)/d.aliasUpperDenominator

private def numerator (z : Table1BlockCounts 9 8) : ℕ :=
  table1Threshold17Budget1Input.aliasUpperNumerator 9 8 z.1.val z.2.val

private def denominator : ℕ := table1Threshold17Budget1Input.aliasUpperDenominator

/-- The original alias bound for the T=17, budget-one threshold row.
Both rational bases are the exact choices of the numerical certificate. -/
theorem table1Threshold17Budget1_aliasBoundPrecise (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z)
    (hUpper : ∀ z, p z ≤ table1Threshold17Budget1Input.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (55621/50000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (112681/100000) 500 256 ≤
        (1352336983660/10^18 : ℝ) := by
  have hm₁ := table1_axisMoment_product_le_of_scaled_rows p numerator (fun z => z.1.val)
    (k := 9) (D := denominator) (A := 55621) (B := 50000)
    (U := 1026172277713792210) (S := 10^18)
    Table1Threshold17AliasInteger.denominator_pos (by decide) (by decide) (by decide)
    (fun z => Nat.le_of_lt_succ z.1.isLt) hp hUpper Table1Threshold17AliasInteger.firstAxisMassCertificate
  have hm₂ := table1_axisMoment_product_le_of_scaled_rows p numerator (fun z => z.2.val)
    (k := 8) (D := denominator) (A := 112681) (B := 100000)
    (U := 1029177607818534134) (S := 10^18)
    Table1Threshold17AliasInteger.denominator_pos (by decide) (by decide) (by decide)
    (fun z => Nat.le_of_lt_succ z.2.isLt) hp hUpper Table1Threshold17AliasInteger.secondAxisMassCertificate
  have h₁ := table1_chernoffBound_le_of_rational_product p (fun z => z.1.val) 500 256
    (A := 55621) (B := 50000) (U := 1026172277713792210) (S := 10^18)
    (u := 1165089073044) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp hm₁ Table1Threshold17AliasInteger.firstAxisPowerCertificate
  have h₂ := table1_chernoffBound_le_of_rational_product p (fun z => z.2.val) 500 256
    (A := 112681) (B := 100000) (U := 1029177607818534134) (S := 10^18)
    (u := 187247910616) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp hm₂ Table1Threshold17AliasInteger.secondAxisPowerCertificate
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem table1Threshold17Budget1_aliasBound (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z)
    (hUpper : ∀ z, p z ≤ table1Threshold17Budget1Input.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (55621/50000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (112681/100000) 500 256 ≤
        (135233699/10^14 : ℝ) :=
  (table1Threshold17Budget1_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
