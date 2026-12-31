import V8Math.PairIntervals

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def tableY0 := 1/3 - 2*(pairM₀*pairC) + (4/3+pairStar+pairM₁)*pairC^2 - 3/2*pairC^4
def tableY1 := 2*((4/3+pairStar+pairM₁)*pairC^2) - 2*(pairM₀*pairC) - 4*pairC^4
def tableY2 := 3*pairC^4 - (4/3+pairStar+pairM₁)*pairC^2
def tableY4 := 1/2*pairC^4

theorem tableY0_range : RealBracket tableY0 0.2862207 0.286221 := by
  have h1 := (range_m₀.mul range_c (by norm_num) (by norm_num)).scale 2 (by norm_num)
  have h2 := (((RealBracket.exactVal (4/3)).add range_star).add range_m₁).mul
    (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  have h4 := (range_c.pow 4 (by norm_num)).scale (3/2) (by norm_num)
  exact ((((RealBracket.exactVal (1/3)).sub h1).add h2).sub h4).widen (by norm_num) (by norm_num)

theorem tableY1_range : RealBracket tableY1 0.2801922 0.2801926 := by
  have h1 := (range_m₀.mul range_c (by norm_num) (by norm_num)).scale 2 (by norm_num)
  have h2 := (((RealBracket.exactVal (4/3)).add range_star).add range_m₁).mul
    (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  have h4 := (range_c.pow 4 (by norm_num)).scale 4 (by norm_num)
  exact (((h2.scale 2 (by norm_num)).sub h1).sub h4).widen (by norm_num) (by norm_num)

theorem tableY2_range : RealBracket tableY2 0.4832645 0.4832648 := by
  have h2 := (((RealBracket.exactVal (4/3)).add range_star).add range_m₁).mul
    (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  have h4 := (range_c.pow 4 (by norm_num)).scale 3 (by norm_num)
  exact (h4.sub h2).widen (by norm_num) (by norm_num)

theorem tableY4_range : RealBracket tableY4 0.81056946 0.81056948 :=
  ((range_c.pow 4 (by norm_num)).scale (1/2) (by norm_num)).widen (by norm_num) (by norm_num)

def tableJ2 := (1/3+pairStar)*pairC^2
def tableJ3 := 2*((pairM₀+pairM₂)*pairC^3)
def tableJ4 := (1/3)*((8/3+13/3*pairStar+3*pairM₁)*pairC^4)
def tableJ5 := 3/2*pairC^6
def tableJ6 := 3/10*pairC^6

theorem tableJ2_range : RealBracket tableJ2 2.29634318 2.29634320 := by
  have h := ((RealBracket.exactVal (1/3)).add range_star).mul
    (range_c.pow 2 (by norm_num)) (by norm_num) (by norm_num)
  exact h.widen (by norm_num) (by norm_num)

theorem tableJ3_range : RealBracket tableJ3 4.4868715 4.4868717 := by
  have h := (range_m₀.add range_m₂).mul (range_c.pow 3 (by norm_num)) (by norm_num) (by norm_num)
  exact (h.scale 2 (by norm_num)).widen (by norm_num) (by norm_num)

theorem tableJ4_range : RealBracket tableJ4 5.91577248 5.91577253 := by
  have h := (((RealBracket.exactVal (8/3)).add (range_star.scale (13/3) (by norm_num))).add
    (range_m₁.scale 3 (by norm_num))).mul (range_c.pow 4 (by norm_num)) (by norm_num) (by norm_num)
  exact (h.scale (1/3) (by norm_num)).widen (by norm_num) (by norm_num)

theorem tableJ5_range : RealBracket tableJ5 3.09614730 3.09614733 :=
  ((range_c.pow 6 (by norm_num)).scale (3/2) (by norm_num)).widen (by norm_num) (by norm_num)

theorem tableJ6_range : RealBracket tableJ6 0.61922946 0.61922947 :=
  ((range_c.pow 6 (by norm_num)).scale (3/10) (by norm_num)).widen (by norm_num) (by norm_num)

end
end V8.RealModel
