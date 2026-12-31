import V8Math.TailMoments
import Mathlib.Analysis.Convex.Mul

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {ε m : ℝ} {h : ℝ → ℝ}

theorem pilot_power_shift {x r : ℝ} (hm : 0 < m) (hr : |r-1| ≤ 0.03) (j : ℕ) :
    |x-1|^j ≤ (m/(m+0.03)*((m+0.03)/m)^j)*|x-r|^j +
      0.03/(m+0.03)*(m+0.03)^j := by
  have ha : |x-1| ≤ |x-r|+0.03 :=
    (abs_sub_le x r 1).trans (add_le_add le_rfl hr)
  have hu : 0 ≤ (m+0.03)/m*|x-r| := by positivity
  have hv : 0 ≤ m+0.03 := by positivity
  have hs : m/(m+0.03)+0.03/(m+0.03) = 1 := by field_simp
  have he := (convexOn_pow (𝕜 := ℝ) j).2 (show _ ∈ Ici (0:ℝ) from hu)
    (show _ ∈ Ici (0:ℝ) from hv) (by positivity) (by positivity) hs
  simp only [smul_eq_mul] at he
  rw [show m/(m+0.03)*((m+0.03)/m*|x-r|)+0.03/(m+0.03)*(m+0.03) = |x-r|+0.03 by
    field_simp, mul_pow,← mul_assoc] at he
  exact (pow_le_pow_left₀ (abs_nonneg _) ha j).trans he

theorem pilot_bias_near (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    |shapeBias h-1| ≤ 0.03 := by
  exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hh.bias_bound).2]⟩

theorem pilotGood_abs_moment (hp : PilotBand n ε) (hh : BandShape h)
    (hr : 0.97 ≤ shapeBias h) (hk : 0 < k) (hm : 0 < m)
    (hb : 2*(2*0.01604)^k*(k.factorial:ℝ) ≤ m^(2*k)) :
    (∫ y, |pilotZ n ε y-1|^(2*k) ∂goodLaw n ε h) ≤ (m+0.03)^(2*k) := by
  let _ := hh.prob hp.unit
  let A := m/(m+0.03)*((m+0.03)/m)^(2*k)
  let B := 0.03/(m+0.03)*(m+0.03)^(2*k)
  have hA : 0 ≤ A := by unfold A;positivity
  have hx := pilot_abs_int hp hh (shapeBias h) (2*k)
  have hy := pilot_abs_int hp hh 1 (2*k)
  have hmom : (∫ y, |pilotZ n ε y-shapeBias h|^(2*k) ∂pilotLaw n ε h) ≤ m^(2*k) := by
    apply (pilot_even_moment hp hh hk).trans
    refine le_trans ?_ hb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by norm_num) hp.var_pos.le) (by linarith only [hp.var_bound]) _) (by norm_num))
      (Nat.cast_nonneg _)
  apply le_trans (setIntegral_le_integral hy (ae_of_all _ fun y => pow_nonneg (abs_nonneg _) _))
  have hz := integral_mono hy ((hx.const_mul A).add (integrable_const B))
    (fun y => pilot_power_shift (x := pilotZ n ε y) hm (pilot_bias_near hh hr) (2*k))
  simp only [Pi.add_apply] at hz
  rw [integral_add (hx.const_mul A) (integrable_const B),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hz
  apply (hz.trans (add_le_add (mul_le_mul_of_nonneg_left hmom hA) le_rfl)).trans
  unfold A B
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem pilot_m4 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, |pilotZ n ε y-1|^4 ∂goodLaw n ε h) ≤ 0.0067 := by
  exact (pilotGood_abs_moment hp hh hr (k := 2) (by norm_num)
    (by norm_num : (0:ℝ) < 0.254) (by norm_num [Nat.factorial])).trans (by norm_num)

theorem pilot_m6 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, |pilotZ n ε y-1|^6 ∂goodLaw n ε h) ≤ 0.0008 := by
  exact (pilotGood_abs_moment hp hh hr (k := 3) (by norm_num)
    (by norm_num : (0:ℝ) < 0.272) (by norm_num [Nat.factorial])).trans (by norm_num)

end
end V8.RealModel
