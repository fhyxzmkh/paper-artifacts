import V8Math.MillLower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millS (N k : ℕ) := 1/(((N-3*k : ℕ):ℝ)*millUnit^2)
def millBudget (k : ℕ) := k*(0.012:ℝ)^2
def millCeiling (N k : ℕ) :=
  1+millS N k+millBudget k*(-0.7394+0.025*0.0112+0.74^2*millBudget k)+
  (0.02*millS N k)^2/0.12+1/10^17

namespace MillCheck

def lo : ℚ := 0.0000916732472209
def hi : ℚ := 0.000091673247221
def D (k : ℕ) : ℚ := 0.001+0.0002*k
def J (k : ℕ) : ℚ := 1-D k^2/6+D k^4/40-D k^6/336
def Y (k : ℕ) : ℚ :=
  0.012^2*(1-0.79788456*D k*(2/3-D k^2/15))-lo*J k^2+0.012^4/(6*(1-0.012^2))
def B (k : ℕ) : ℚ := 100*hi*Y k
def F (k : ℕ) : ℚ := 0.798*0.012^2/(D k*(1-0.012))
def W2 (N k : ℕ) : ℚ := 1/(lo*J k^2*(N+100))
def C2 (N k p : ℕ) : ℚ := p*F k/N*(p*(1.025*0.012)^2+100*hi^2)
def alpha (N k p : ℕ) : ℚ := W2 N k+2*((p:ℚ)+1)*Y k
def base (N k p : ℕ) : ℚ :=
  J k^2*(1-((p:ℚ)-1+2*alpha N k p)*Y k)+(1-hi-B k)/(hi*(N+100))-1/10^15
def penalty (N k p : ℕ) : ℚ := J k^4*4*W2 N k*C2 N k p
def S (N k : ℕ) : ℚ := 1/(((N-3*k : ℕ):ℚ)*lo)
def q (k : ℕ) : ℚ := k*0.012^2
def upper (N k : ℕ) : ℚ :=
  1+S N k+q k*(-0.7394+0.025*0.0112+0.74^2*q k)+(0.02*S N k)^2/0.12+1/10^17
def cert (N k p : ℕ) (L : ℚ) : Bool :=
  decide (0 < base N k p-L ∧ penalty N k p < (base N k p-L)^2)

set_option maxRecDepth 6000

theorem one_million_check : cert 1000000 100 204 1.00041927 = true := by decide +kernel
theorem five_million_check : cert 5000000 1 3 1.002075708 = true := by decide +kernel

end MillCheck

end
end V8.RealModel
