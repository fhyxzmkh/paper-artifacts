import V8Math.PilotAverage
import V8Math.RowTerms

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rowX : PilotPoly := ⟨pairScoreVariance,0,pairC^2,0,0,0,0⟩
def rowY : PilotPoly := ⟨tableY0,tableY1,-tableY2,0,tableY4,0,0⟩
def rowJ : PilotPoly :=
  ⟨tableJ2-tableJ3+tableJ4-tableJ5+tableJ6,
   2*tableJ2-3*tableJ3+4*tableJ4-5*tableJ5+6*tableJ6,
   tableJ2-3*tableJ3+6*tableJ4-10*tableJ5+15*tableJ6,
   4*tableJ4-tableJ3-10*tableJ5+20*tableJ6,
   tableJ4-5*tableJ5+15*tableJ6,6*tableJ6-tableJ5,tableJ6⟩

def upperX : PilotPoly := ⟨0.0601, 0, 1.27324, 0, 0, 0, 0⟩
def upperY : PilotPoly := ⟨0.28623, 0.2802, 0.48327, 0, 0.81057, 0, 0⟩
def upperJ : PilotPoly := ⟨1.24833, 3.02981, 2.65734, 0.59934, 0.27653, 0.61923, 0.61923⟩

theorem rowX_eq (z : ℝ) : pairX (pairC*z) = rowX.eval (z-1) := by
  unfold pairX rowX PilotPoly.eval
  ring

theorem rowY_eq (z : ℝ) : pairY (pairC*z) = rowY.eval (z-1) := by
  unfold pairY rowY PilotPoly.eval tableY0 tableY1 tableY2 tableY4
  ring

theorem rowJ_eq (z : ℝ) : pairJGram (pairC*z) = rowJ.eval (z-1) := by
  unfold pairJGram rowJ PilotPoly.eval tableJ2 tableJ3 tableJ4 tableJ5 tableJ6
  ring

theorem rowX_cover : rowX.Covers upperX := by
  refine ⟨range_v.widen (by norm_num) (by norm_num [upperX]),RealBracket.exactVal 0,
    (range_c.pow 2 (by norm_num)).abs_bound (by norm_num [upperX]) (by norm_num [upperX]),
    ?_,?_,?_,?_⟩ <;> norm_num [rowX,upperX]

theorem rowY_cover : rowY.Covers upperY := by
  refine ⟨tableY0_range.widen (by norm_num) (by norm_num [upperY]),
    tableY1_range.widen (by norm_num) (by norm_num [upperY]),?_,?_,
    tableY4_range.abs_bound (by norm_num [upperY]) (by norm_num [upperY]),?_,?_⟩
  · change |-tableY2| ≤ (0.48327:ℝ)
    rw [abs_neg]
    exact tableY2_range.abs_bound (by norm_num) (by norm_num)
  all_goals norm_num [rowY,upperY]

theorem rowJ_cover : rowJ.Covers upperJ := by
  have h2 := tableJ2_range
  have h3 := tableJ3_range
  have h4 := tableJ4_range
  have h5 := tableJ5_range
  have h6 := tableJ6_range
  constructor
  · exact ((((h2.sub h3).add h4).sub h5).add h6).widen (by norm_num) (by norm_num [upperJ])
  · exact (((((h2.scale 2 (by norm_num)).sub (h3.scale 3 (by norm_num))).add
      (h4.scale 4 (by norm_num))).sub (h5.scale 5 (by norm_num))).add
      (h6.scale 6 (by norm_num))).widen (by norm_num) (by norm_num [upperJ])
  · exact ((((h2.sub (h3.scale 3 (by norm_num))).add (h4.scale 6 (by norm_num))).sub
      (h5.scale 10 (by norm_num))).add (h6.scale 15 (by norm_num))).abs_bound
      (by norm_num [upperJ]) (by norm_num [upperJ])
  · exact ((((h4.scale 4 (by norm_num)).sub h3).sub (h5.scale 10 (by norm_num))).add
      (h6.scale 20 (by norm_num))).abs_bound (by norm_num [upperJ]) (by norm_num [upperJ])
  · exact ((h4.sub (h5.scale 5 (by norm_num))).add (h6.scale 15 (by norm_num))).abs_bound
      (by norm_num [upperJ]) (by norm_num [upperJ])
  · exact ((h6.scale 6 (by norm_num)).sub h5).abs_bound (by norm_num [upperJ]) (by norm_num [upperJ])
  · exact h6.abs_bound (by norm_num [upperJ]) (by norm_num [upperJ])

end
end V8.RealModel
