import V8Math.BasicRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rowXY : PilotPoly :=
  ⟨pairScoreVariance*tableY0,pairScoreVariance*tableY1,
    pairC^2*tableY0-pairScoreVariance*tableY2,pairC^2*tableY1,
    pairScoreVariance*tableY4-pairC^2*tableY2,0,pairC^2*tableY4⟩
def rowQ : PilotPoly :=
  ⟨2*tableY0+pairScoreVariance^2,2*tableY1,
    2*(pairScoreVariance*pairC^2)-2*tableY2,0,2*tableY4+pairC^4,0,0⟩
def rowR : PilotPoly :=
  ⟨3*tableY0+3*pairScoreVariance^2,3*tableY1,
    6*(pairScoreVariance*pairC^2)-3*tableY2,0,3*tableY4+3*pairC^4,0,0⟩
def rowX3 : PilotPoly :=
  ⟨pairScoreVariance^3,0,3*(pairScoreVariance^2*pairC^2),0,3*(pairScoreVariance*pairC^4),0,pairC^6⟩

def upperXY : PilotPoly := ⟨0.01721, 0.01684, 0.33539, 0.35676, 0.56661, 0, 1.03205⟩
def upperQ : PilotPoly := ⟨0.57606, 0.56039, 0.81351, 0, 3.24228, 0, 0⟩
def upperR : PilotPoly := ⟨0.8695, 0.84058, 0.99072, 0, 7.29513, 0, 0⟩
def upperX3 : PilotPoly := ⟨0.00022, 0, 0.0138, 0, 0.29227, 0, 2.0641⟩

theorem rowXY_eq (z : ℝ) :
    pairX (pairC*z)*pairY (pairC*z) = rowXY.eval (z-1) := by
  rw [rowX_eq,rowY_eq]
  unfold rowXY rowX rowY PilotPoly.eval
  ring

theorem rowQ_eq (z : ℝ) :
    2*pairY (pairC*z)+pairX (pairC*z)^2 = rowQ.eval (z-1) := by
  rw [rowX_eq,rowY_eq]
  unfold rowQ rowX rowY PilotPoly.eval
  ring

theorem rowR_eq (z : ℝ) :
    3*pairY (pairC*z)+3*pairX (pairC*z)^2 = rowR.eval (z-1) := by
  rw [rowX_eq,rowY_eq]
  unfold rowR rowX rowY PilotPoly.eval
  ring

theorem rowX3_eq (z : ℝ) :
    pairX (pairC*z)^3 = rowX3.eval (z-1) := by
  rw [rowX_eq]
  unfold rowX3 rowX PilotPoly.eval
  ring

theorem rowXY_cover : rowXY.Covers upperXY := by
  have hx := range_c.pow 2 (by norm_num)
  have hv := range_v
  constructor
  · exact (hv.mul tableY0_range (by norm_num) (by norm_num)).widen
      (by norm_num) (by norm_num [upperXY])
  · exact (hv.mul tableY1_range (by norm_num) (by norm_num)).widen
      (by norm_num) (by norm_num [upperXY])
  · exact ((hx.mul tableY0_range (by norm_num) (by norm_num)).sub
      (hv.mul tableY2_range (by norm_num) (by norm_num))).abs_bound
      (by norm_num [upperXY]) (by norm_num [upperXY])
  · exact (hx.mul tableY1_range (by norm_num) (by norm_num)).abs_bound
      (by norm_num [upperXY]) (by norm_num [upperXY])
  · exact ((hv.mul tableY4_range (by norm_num) (by norm_num)).sub
      (hx.mul tableY2_range (by norm_num) (by norm_num))).abs_bound
      (by norm_num [upperXY]) (by norm_num [upperXY])
  · norm_num [rowXY,upperXY]
  · exact (hx.mul tableY4_range (by norm_num) (by norm_num)).abs_bound
      (by norm_num [upperXY]) (by norm_num [upperXY])

theorem rowQ_cover : rowQ.Covers upperQ := by
  have h := range_v.mul (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  constructor
  · exact ((tableY0_range.scale 2 (by norm_num)).add
      (range_v.pow 2 (by norm_num))).widen (by norm_num) (by norm_num [upperQ])
  · exact (tableY1_range.scale 2 (by norm_num)).widen (by norm_num) (by norm_num [upperQ])
  · exact ((h.scale 2 (by norm_num)).sub (tableY2_range.scale 2 (by norm_num))).abs_bound
      (by norm_num [upperQ]) (by norm_num [upperQ])
  · norm_num [rowQ,upperQ]
  · exact ((tableY4_range.scale 2 (by norm_num)).add
      (range_c.pow 4 (by norm_num))).abs_bound
      (by norm_num [upperQ]) (by norm_num [upperQ])
  · norm_num [rowQ,upperQ]
  · norm_num [rowQ,upperQ]

theorem rowR_cover : rowR.Covers upperR := by
  have h := range_v.mul (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  constructor
  · exact ((tableY0_range.scale 3 (by norm_num)).add
      ((range_v.pow 2 (by norm_num)).scale 3 (by norm_num))).widen (by norm_num) (by norm_num [upperR])
  · exact (tableY1_range.scale 3 (by norm_num)).widen (by norm_num) (by norm_num [upperR])
  · exact ((h.scale 6 (by norm_num)).sub (tableY2_range.scale 3 (by norm_num))).abs_bound
      (by norm_num [upperR]) (by norm_num [upperR])
  · norm_num [rowR,upperR]
  · exact ((tableY4_range.scale 3 (by norm_num)).add
      ((range_c.pow 4 (by norm_num)).scale 3 (by norm_num))).abs_bound
      (by norm_num [upperR]) (by norm_num [upperR])
  · norm_num [rowR,upperR]
  · norm_num [rowR,upperR]

theorem rowX3_cover : rowX3.Covers upperX3 := by
  constructor
  · exact (range_v.pow 3 (by norm_num)).widen (by norm_num) (by norm_num [upperX3])
  · exact RealBracket.exactVal 0
  · exact (((range_v.pow 2 (by norm_num)).mul (range_c.pow 2 (by norm_num))
      (by norm_num) (by norm_num)).scale 3 (by norm_num)).abs_bound
      (by norm_num [upperX3]) (by norm_num [upperX3])
  · norm_num [rowX3,upperX3]
  · exact ((range_v.mul (range_c.pow 4 (by norm_num)) (by norm_num) (by norm_num)).scale 3
      (by norm_num)).abs_bound (by norm_num [upperX3]) (by norm_num [upperX3])
  · norm_num [rowX3,upperX3]
  · exact (range_c.pow 6 (by norm_num)).abs_bound (by norm_num [upperX3]) (by norm_num [upperX3])

end
end V8.RealModel
