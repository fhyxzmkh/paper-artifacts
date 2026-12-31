import V8Math.GrandAverage
import V8Math.LinearWindow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {m : ℕ} {x ε : ℝ}

theorem loose_exp (hx : 256 ≤ x) : 8*x^2 ≤ exp (x-1/2) := by
  have hu : x/3 ≤ exp ((x-1/2)/3) := by linarith [add_one_le_exp ((x-1/2)/3)]
  have ht := pow_le_pow_left₀ (show 0 ≤ x/3 by linarith) hu 3
  rw [← Real.exp_natCast_mul,show ((3:ℕ):ℝ)*((x-1/2)/3) = x-1/2 by norm_num;ring] at ht
  apply le_trans _ ht
  have hp : 0 < x := by linarith
  field_simp
  linarith

theorem loose_mills (hx : 256 ≤ x) (hm : (m:ℝ)*ε^2 = exp (x^2/2)) :
    x ≤ m*ε^2*Q (x-1) := by
  have hp : 0 < x := by linarith
  have hr : 1/(2*x) ≤ (x-1)/((x-1)^2+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hr (phi_pos (x-1)).le
  rw [hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans (mills_lower _)) (exp_pos _).le)
  have he : exp (x^2/2) * phi (x-1) = stdPeak*exp (x-1/2) := by
    rw [phi_eq,mul_left_comm,← exp_add,show x^2/2+ -(x-1)^2/2 = x-1/2 by ring]
    rfl
  rw [← mul_assoc,he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hi := mul_le_mul (show 0.25 ≤ stdPeak by linarith [peak_interval.1])
    (loose_exp hx) (by positivity) (by linarith [peak_interval.1])
  linarith

theorem loose_threshold (he : ε ∈ Ioc (0:ℝ) (1/2)) (hx : 256 ≤ x)
    (hm : (m:ℝ)*ε^2 = exp (x^2/2)) :
    countRisk m ε (x-2) ≤ (1+32/x)*(radius ε^2/x^2) := by
  have hn : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hm
    exact (exp_pos _).ne hm)
  have hp : 0 < x := by linarith
  have ha := (radius_bounds he.1 he.2).1
  have hu : ε^2 ≤ 4*radius ε^2 := by
    nlinarith [(radius_compare he).1,he.1]
  have hv : 2/(m*Q (x-1)) ≤ 8*radius ε^2/x := by
    rw [div_le_div_iff₀ (mul_pos (by positivity) (Q_pos _)) hp]
    have h := mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity : (0:ℝ) ≤ m) (Q_pos (x-1)).le)
    linarith [loose_mills hx hm]
  have hd : x-3 ≤ H (x-3) := (le_div_iff₀ (Q_pos _)).mpr (mills _)
  have hh := (countRisk_le hn ⟨he.1.le,he.2⟩ (x-2)).trans (count hn ⟨he.1.le,he.2⟩ _)
  rw [show x-2+1 = x-1 by ring,show x-2-1 = x-3 by ring] at hh
  apply hh.trans
  have hr : 0 < x-3 := by linarith
  apply (div_le_div_of_nonneg_right (add_le_add (le_refl _) hv) (sq_nonneg _)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (pow_pos hr 2)
    (pow_le_pow_left₀ hr.le hd 2)).trans
  field_simp
  nlinarith

end
end V8.RealModel
