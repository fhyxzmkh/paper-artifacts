import V8Math.PairConstants

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure RealBracket (x lo hi : ℝ) : Prop where
  lower : lo ≤ x
  upper : x ≤ hi

namespace RealBracket
variable {x y l u a b : ℝ}

theorem exactVal (r : ℝ) : RealBracket r r r := ⟨le_rfl,le_rfl⟩

theorem widen (hx : RealBracket x l u) (hl : a ≤ l) (hu : u ≤ b) : RealBracket x a b :=
  ⟨hl.trans hx.lower,hx.upper.trans hu⟩

theorem add (hx : RealBracket x l u) (hy : RealBracket y a b) :
    RealBracket (x+y) (l+a) (u+b) := ⟨add_le_add hx.lower hy.lower,add_le_add hx.upper hy.upper⟩

theorem sub (hx : RealBracket x l u) (hy : RealBracket y a b) :
    RealBracket (x-y) (l-b) (u-a) := ⟨sub_le_sub hx.lower hy.upper,sub_le_sub hx.upper hy.lower⟩

theorem mul (hx : RealBracket x l u) (hy : RealBracket y a b) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    RealBracket (x*y) (l*a) (u*b) :=
  ⟨mul_le_mul hx.lower hy.lower ha (hl.trans hx.lower),
    mul_le_mul hx.upper hy.upper (ha.trans hy.lower) ((hl.trans hx.lower).trans hx.upper)⟩

theorem pow (hx : RealBracket x l u) (k : ℕ) (hl : 0 ≤ l) :
    RealBracket (x^k) (l^k) (u^k) :=
  ⟨pow_le_pow_left₀ hl hx.lower _,pow_le_pow_left₀ (hl.trans hx.lower) hx.upper _⟩

theorem scale (hx : RealBracket x l u) (c : ℝ) (hc : 0 ≤ c) :
    RealBracket (c*x) (c*l) (c*u) :=
  ⟨mul_le_mul_of_nonneg_left hx.lower hc,mul_le_mul_of_nonneg_left hx.upper hc⟩

theorem abs_bound (hx : RealBracket x l u) (hl : -a ≤ l) (hu : u ≤ a) : |x| ≤ a :=
  abs_le.mpr ⟨hl.trans hx.lower,hx.upper.trans hu⟩

end RealBracket

theorem range_c : RealBracket pairC 1.128379167 1.128379168 :=
  ⟨pairC_range.1,pairC_range.2⟩

theorem range_m₀ : RealBracket pairM₀ 0.88425783 0.88425785 :=
  ⟨pairM₀_range.1,pairM₀_range.2⟩

theorem range_m₁ : RealBracket pairM₁ 0.636619772 0.636619773 :=
  ⟨pairM₁_range.1,pairM₁_range.2⟩

theorem range_m₂ : RealBracket pairM₂ 0.67726544 0.67726546 :=
  ⟨pairM₂_range.1,pairM₂_range.2⟩

theorem range_star : RealBracket pairStar 1.470210387 1.470210389 :=
  ⟨pairStar_range.1,pairStar_range.2⟩

theorem range_v : RealBracket pairScoreVariance 0.060093788 0.060093789 := by
  refine ⟨pairScoreVariance_sharp,?_⟩
  rw [pairScoreVariance,sub_le_comm,le_div_iff₀ pi_pos]
  linarith only [Real.pi_lt_d20]

end
end V8.RealModel
