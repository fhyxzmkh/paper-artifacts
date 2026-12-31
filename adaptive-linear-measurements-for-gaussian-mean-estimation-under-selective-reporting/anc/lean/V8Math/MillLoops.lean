import V8Math.MillCheck

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace MillCheck
set_option maxRecDepth 12000

def smallCase (i : ℕ) :=
  cert 5000000 (i+1) (2*(i+1)+1) (upper 5000000 (i+1)+0.00000045)

def largeCase (i : ℕ) :=
  cert 1000000 (i+50) (2*(i+50)+2) (upper 1000000 (i+50)+0.000019)

theorem one_gap_check : cert 1000000 100 204 (upper 1000000 100+0.000037) = true :=
  by decide +kernel

theorem one_ceiling_check : upper 1000000 100 < 1.00038221 := by decide +kernel
theorem five_ceiling_check : upper 5000000 1 < 1.00207526 := by decide +kernel

theorem small_check : (List.range 100).all smallCase = true := by decide +kernel
theorem large_check : (List.range 51).all largeCase = true := by decide +kernel

end MillCheck

end
end V8.RealModel
