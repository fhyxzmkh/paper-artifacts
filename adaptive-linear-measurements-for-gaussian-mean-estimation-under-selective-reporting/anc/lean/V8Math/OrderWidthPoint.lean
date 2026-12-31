import V8Math.OrderZone

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def scaledWidth (A t τ x : ℝ) := A*(1/t-(1+clippedLog τ x)/t^3)
def centralWidth (A t : ℝ) := A*(1/t-2/t^3)

structure Endpoints (p q : ℝ → ℝ) (ε τ : ℝ) : Prop where
  upper : ∀ x, 0 < x → Q (p x) = min x (2*τ)/(1+ε)
  lower : ∀ x, 0 < x → Q (q x) = min x (2*τ)/(1-ε)

variable {ε t x : ℝ} {p q : ℝ → ℝ} (z : Zone n ε t)
include z

theorem Zone.adjust : |offset t ε n| ≤ 4/t^2 := by
  rw [abs_of_nonpos z.shift.2]
  have hh := z.shift.1
  rw [neg_div] at hh
  linarith only [hh]

theorem Zone.shift_le : |offset t ε n| ≤ 1 :=
  z.adjust.trans ((div_le_one (sq_pos_of_pos z.tp)).mpr (by nlinarith [z.big]))

theorem Zone.rank_formula (hx : 0 < x) :
    rankCenter t ε n (min x (2*cutoff t ε n)) = clippedLog (cutoff t ε n) x + offset t ε n := by
  have he := z.tau_pos
  rw [rankCenter,clippedLog,log_div he.ne' (lt_min hx (by positivity)).ne']

theorem Zone.rank_norm (hx : 0 < x) :
    1+(|rankCenter t ε n (min x (2*cutoff t ε n))|+radius ε)^2 ≤
      10+3*logExcess (cutoff t ε n) x^2 := by
  let w := clippedLog (cutoff t ε n) x
  have h : |rankCenter t ε n (min x (2*cutoff t ε n))|+radius ε ≤ |w|+2 := by
    rw [z.rank_formula hx]
    linarith only [abs_add_le w (offset t ε n),z.au,z.shift_le]
  have hp := z.ap
  have hl := pow_le_pow_left₀ (by positivity) h 2
  have hw : w^2 ≤ 1+logExcess (cutoff t ε n) x^2 := clipped_sq z.tau_pos hx
  nlinarith only [hl,hw,sq_abs w,sq_nonneg (|w|-1)]

theorem Zone.width_error (he : Endpoints p q ε (cutoff t ε n)) (hx : 0 < x) :
    |(p x-q x)/2-scaledWidth (radius ε) t (cutoff t ε n) x| ≤
      (radius ε/t^5)*(1004+300*logExcess (cutoff t ε n) x^2) := by
  have hp := z.ap
  have ht := z.tp
  have hu := z.tau_pos
  let v := min x (2*cutoff t ε n)
  obtain ⟨a,b,ha,hb,hh⟩ := rank_width (by linarith [z.big] : 4 ≤ t) z.sel.1 z.sel.2
    (by exact_mod_cast z.np) z.equation (show 0 < v from lt_min hx (by positivity)) (min_le_right _ _)
  rw [Q_anti.injective (ha.trans (he.upper x hx).symm),
    Q_anti.injective (hb.trans (he.lower x hx).symm)] at hh
  apply (abs_sub_le _ (radius ε*(1/t-(1+rankCenter t ε n v)/t^3)) _).trans
  have e : radius ε*(1/t-(1+rankCenter t ε n v)/t^3)-scaledWidth (radius ε) t (cutoff t ε n) x =
      -(radius ε*offset t ε n/t^3) := by
    unfold v scaledWidth
    rw [z.rank_formula hx]
    ring
  rw [e,abs_neg,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (pow_pos ht 3)]
  apply (add_le_add hh (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left z.adjust hp.le) (pow_pos ht 3).le)).trans
  have hh' := z.rank_norm hx
  unfold v
  field_simp
  linarith only [hh']

end Ranks

end
end V8.RealModel
