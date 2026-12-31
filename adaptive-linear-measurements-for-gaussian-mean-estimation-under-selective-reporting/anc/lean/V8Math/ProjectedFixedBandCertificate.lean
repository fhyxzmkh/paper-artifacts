import V8Math.ProjectedFixedRiskCertificate
import V8Math.BandPanelTable

set_option autoImplicit false

namespace V8.RealModel.QuadCheck

abbrev FixedRowCertificate (m H L : ℕ) : Prop :=
  FixedPriorChecks H ∧ FixedRiskChecks m H ∧
    (frac L 1000000).hi < (fixedRowEvaluate m H).riskLower.lo

theorem FixedRowCertificate.lower {N m H L : ℕ} (h : FixedRowCertificate m H L) (hm : m ≤ N) :
    (L:ℝ)/1000000 < fixedMinimax N m (1/2) :=
  fixedRow_lower hm h.1 h.2.1 h.2.2

abbrev FixedBandExpandedCertificate (numerator denominator : ℕ) (r : BandTableRow) : Prop :=
  FixedRowCertificate (bandExpandedQueries numerator denominator r.queries)
    r.priorHundredThousandths r.lowerMillionths

abbrev FixedBandEqualCertificate (r : BandTableRow) : Prop :=
  FixedRowCertificate r.queries (1013*r.priorHundredThousandths/1000) (r.equalBudgetLowerMillionths.getD 0)

end V8.RealModel.QuadCheck
