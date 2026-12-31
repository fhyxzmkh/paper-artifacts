import V8Math.OrderWidthPoint

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def rankMean (n k : ℕ) (f : ℝ → ℝ) := ∫ y, average k f y ∂uniformSample n

variable {k : ℕ} {τ A t : ℝ}

theorem scaled_affine (A t τ x : ℝ) :
    scaledWidth A t τ x = A*(1/t-1/t^3)-(A/t^3)*clippedLog τ x := by
  unfold scaledWidth
  ring

theorem scaled_total (h : Cut n k τ) (A t : ℝ) (y : Reports n) :
    average k (scaledWidth A t τ) y =
    A*(1/t-1/t^3)-(A/t^3)*average k (clippedLog τ) y := by
  rw [show scaledWidth A t τ = (fun x => A*(1/t-1/t^3)-(A/t^3)*clippedLog τ x)
    from funext (scaled_affine _ _ _),average_sub k (fun _ => _) (fun x => _*clippedLog τ x),
    h.constant,average_smul]

theorem scaled_integral (h : Cut n k τ) (A t : ℝ) :
    Integrable (average k (scaledWidth A t τ)) (uniformSample n) ∧
    rankMean n k (scaledWidth A t τ) =
      A*(1/t-1/t^3)-(A/t^3)*rankMean n k (clippedLog τ) := by
  have hi := ((log_lip h.tp).average_lp h).integrable (by norm_num)
  have hh : average (n := n) k (scaledWidth A t τ) = (fun y =>
      A*(1/t-1/t^3)-(A/t^3)*average k (clippedLog τ) y) := funext (scaled_total h A t)
  unfold rankMean
  rw [hh]
  refine ⟨(integrable_const _).sub (hi.const_mul _),?_⟩
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul]

theorem Zone.scaled_bias {ε : ℝ} (z : Zone n ε t) :
    |rankMean n (ranks t ε) (scaledWidth (radius ε) t (cutoff t ε n)) -
      centralWidth (radius ε) t| ≤ 6*radius ε/t^5 := by
  have ht := z.tp
  have ha := z.ap
  rw [(scaled_integral z.cut _ _).2,centralWidth,
    show ∀ w : ℝ, radius ε*(1/t-1/t^3)-radius ε/t^3*w-radius ε*(1/t-2/t^3) = radius ε/t^3*(1-w) from
      fun w => by ring,abs_mul,abs_of_pos (div_pos ha (pow_pos ht _))]
  have hh : 6/(ranks t ε:ℝ) ≤ 6/t^2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht) z.k_low
  exact (mul_le_mul_of_nonneg_left ((clipped_mean z.cut).trans hh)
    (div_pos ha (pow_pos ht _)).le).trans_eq (by ring)

end Ranks

end
end V8.RealModel
