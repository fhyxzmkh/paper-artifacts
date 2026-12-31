import V8Math.PairMinimax
import V8Math.LinearWindow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signTransport (t x : ℝ) := transportMap standardG (signSignal t) x-x

variable {t : ℝ}

theorem signTransport_map (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    MeasurePreserving (fun x => x+signTransport t x) standardG (signSignal t) := by
  have hb := signSignal_inBand (abs_of_pos ht.1).le (by linarith [ht.2])
  simp only [signTransport,add_sub_cancel]
  exact (gaussian_full _ zero_lt_one).preserving (hb.full (by linarith [ht.2]))

theorem signTransport_meas (ht : t ∈ Ioc (0:ℝ) (1/2)) : Measurable (signTransport t) := by
  have hm := (signTransport_map ht).measurable.sub measurable_id'
  simpa only [Pi.sub_def,add_sub_cancel_left] using hm

theorem signTransport_small (ht : t ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) : |signTransport t x| ≤ 5*t := by
  have hb := signSignal_inBand (abs_of_pos ht.1).le (by linarith [ht.2])
  have hs := hb.transport_distance ⟨ht.1.le,ht.2⟩ zero_lt_one x
  rw [NNReal.coe_one,Real.sqrt_one,div_one] at hs
  have hl := mul_pos ht.1 biasUnit_pos
  have hu := mul_le_of_le_one_right ht.1.le biasUnit_bounds.2.2.2
  unfold signTransport standardG
  rw [abs_le] at hs ⊢
  constructor <;> linarith [hs.1,hs.2]

theorem sign_majorant (t : ℝ) :
    Integrable (fun x => (5*t)^2*(1+x^2/2^2)) standardG ∧
    (∫ x, (5*t)^2*(1+x^2/2^2) ∂standardG) = 125*t^2/4 := by
  have hi := standardG_memLp.integrable_sq.div_const ((2:ℝ)^2)
  refine ⟨((integrable_const _).add hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,integral_div,standardG_second]
  ring

theorem sign_adaptive_cost (ht : t ∈ Ioc (0:ℝ) (1/2)) (N m l : ℕ) (s : ℝ) :
    adaptiveCost m N l 1 s (signTransport t) ≤ ENNReal.ofReal (2^28*m*t^2/s^2) := by
  have h (x : ℝ) : signTransport t x^2*(1+x^2/2^2) ≤ (5*t)^2*(1+x^2/2^2) :=
    mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((signTransport_small ht x).trans (le_abs_self _)))
      (by positivity)
  have hi := (sign_majorant t).1
  have he := (sign_majorant t).2
  unfold standardG at hi he
  apply (adaptiveCost_majorant (by norm_num : (2:ℝ) ≤ 2) hi h).trans
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hh := effective_sq N m l (show (1:ℝ) ≤ 2 by norm_num)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1229000/s^2)) (by positivity : 0 ≤ 125*t^2/4)).trans
  have hn : 0 ≤ (m:ℝ)*t^2/s^2 := by positivity
  ring_nf at hn ⊢
  linarith

end
end V8.RealModel
