import V8Math.MillSmall

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millSimple (N p : ℕ) (d : ℝ) :=
  millJ d^2*(1-p*millY 0.012 d) + (1-millUnit^2-p*millY 0.012 d)/(millUnit^2*(N+100)) - 1/10^15

variable {p : ℕ} {d : ℝ}

theorem mill_simple (N : ℕ) (hp : p ≤ 204) (hd : d ∈ Ioc (0:ℝ) 0.021) :
    millSimple N p d < fixedMinimax N p 0.012 / millUnit^2 := by
  let a := 0.012*millBeta d
  let y := millY 0.012 d
  have hb : (p:ℝ) ≤ 204 := by exact_mod_cast hp
  have hy : 0 ≤ y := (mill_small_y hd).1
  have hy' : p*y ≤ 204*0.000053 :=
    mul_le_mul hb (mill_small_y hd).2 hy (by norm_num)
  have hs := mill_shift_range hd (by norm_num : (0:ℝ) < 0.012)
  have h₀ : 0 < a := hs.1.trans_le hs.2.1
  have h₁ : a ≤ millUnit := hs.2.2
  have h₂ : a^2 ≤ millUnit^2 := pow_le_pow_left₀ h₀.le h₁ 2
  have h₃ : millUnit^2 * millJ d^2 ≤ a^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hs.1.le hs.2.1 2
  have ht := mill_tail_tiny (show |a| ≤ 0.01 by
    rw [abs_of_pos h₀];linarith only [h₁,millUnit_bounds.2])
  have hc : 0 ≤ 1-a^2-2*(p*(y/2)) := by linarith only [hy',h₂,millUnit_sq.2]
  have hm := millSignal_band (by norm_num : (0.012:ℝ) ∈ Icc (0:ℝ) 1) d
  let _ := hm.1
  have ha := mill_alt mill_small_eps hd
  have hf := mill_plain_minimax hm hm.reflect h₀ (by norm_num : (0:ℝ) < 0.1)
    (show 0 ≤ y/2 by positivity) ha ha.reflect hc N
  have hu := millUnit_pos
  rw [lt_div_iff₀ (pow_pos hu _)]
  apply lt_of_lt_of_le _ hf
  have hd' : 0 < (N:ℝ)+100 := by positivity
  have he : (1-millUnit^2-p*y)/(millUnit^2*(N+100))*millUnit^2 =
      (1-millUnit^2-p*y)/(N+100) := by field_simp
  have hx : (1-millUnit^2-p*y)/(N+100) ≤ (1-a^2-2*(p*(y/2)))/(N+100) :=
    div_le_div_of_nonneg_right (by linarith only [h₂]) hd'.le
  have hw := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1-p*y by linarith only [hy'])
  change (millJ d^2*(1-p*y)+(1-millUnit^2-p*y)/(millUnit^2*(N+100))-1/10^15)*millUnit^2 <
    a^2*(1-2*(p*(y/2)))+(1-a^2-2*(p*(y/2)))/(N+1/(0.1:ℝ)^2)-centerTailCost a 0.1
  rw [show (1:ℝ)/0.1^2 = 100 by norm_num,sub_mul,add_mul,he]
  linarith only [hw,hx,ht]

end
end V8.RealModel
