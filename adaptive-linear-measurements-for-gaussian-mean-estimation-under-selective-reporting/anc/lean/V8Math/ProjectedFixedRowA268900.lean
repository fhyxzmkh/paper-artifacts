import V8Math.ProjectedFixedRiskCertificate

open Real
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

theorem fixedPriorCheckA268900 : FixedPriorChecks 14646 :=
  by decide +kernel

theorem fixedRiskCheckA268900 : FixedRiskChecks 336125 14646 :=
  by decide +kernel

theorem fixedRiskArithmeticA268900 :
    (frac 19171 1000000).hi < (fixedRowEvaluate 336125 14646).riskLower.lo :=
  by decide +kernel

theorem fixedRiskPanelA268900 {N : ℕ} (hN : 336125 ≤ N) :
    (19171:ℝ)/1000000 < fixedMinimax N 336125 (1/2) :=
  fixedRow_lower hN fixedPriorCheckA268900 fixedRiskCheckA268900 fixedRiskArithmeticA268900

theorem fixedPriorCheckEqual268900 : FixedPriorChecks 14836 :=
  by decide +kernel

theorem fixedRiskCheckEqual268900 : FixedRiskChecks 268900 14836 :=
  by decide +kernel

theorem fixedRiskArithmeticEqual268900 :
    (frac 19644 1000000).hi < (fixedRowEvaluate 268900 14836).riskLower.lo :=
  by decide +kernel

theorem fixedRiskEqual268900 {N : ℕ} (hN : 268900 ≤ N) :
    (19644:ℝ)/1000000 < fixedMinimax N 268900 (1/2) :=
  fixedRow_lower hN fixedPriorCheckEqual268900 fixedRiskCheckEqual268900 fixedRiskArithmeticEqual268900

end V8.RealModel.QuadCheck

