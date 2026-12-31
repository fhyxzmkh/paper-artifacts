import V8Math.OrderMidpointVar

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 150000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ} {ε t : ℝ} {f g : ℝ → ℝ}

theorem Zone.midpoint_variance_scale (z : Zone n ε t)
    (hf : LogLip f (6/t)) (hg : LogLip g (6/t)) {B : ℝ} (hB : 0 ≤ B)
    (hv : variance (midpointProxy (ranks t ε) (cutoff t ε n) f g) (uniformSample n) ≤
      B / ((ranks t ε:ℝ)*t^2)) :
    variance (tailMidpoint (ranks t ε) f g) (uniformSample n) ≤
      (sqrt B+36/t)^2 / ((ranks t ε:ℝ)*t^2) := by
  let k : ℝ := ranks t ε
  have ht := z.tp
  have hk : 0 < k := z.cut.kp
  have hs : t ≤ sqrt k := (Real.le_sqrt ht.le hk.le).mpr z.k_low
  have hs0 : 0 < sqrt k := Real.sqrt_pos.mpr hk
  have hden : 0 < sqrt k*t := mul_pos hs0 ht
  have hsden : (sqrt k*t)^2 = k*t^2 := by rw [mul_pow,Real.sq_sqrt hk.le]
  have hv' := Real.sqrt_le_sqrt hv
  have he : sqrt (B/(k*t^2)) = sqrt B/(sqrt k*t) := by
    rw [Real.sqrt_div hB, Real.sqrt_mul hk.le, Real.sqrt_sq ht.le]
  have hsmall : 6*(6/t)/k ≤ (36/t)/(sqrt k*t) := by
    have hden' : sqrt k*t ≤ k := by
      nlinarith only [mul_le_mul_of_nonneg_left hs hs0.le,Real.sq_sqrt hk.le]
    calc
      _ = (36/t)/k := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hden'
  have hh := tailMidpoint_variance_le z.cut hf hg
  apply hh.trans
  rw [show (sqrt B+36/t)^2 / (k*t^2) = ((sqrt B+36/t)/(sqrt k*t))^2 by
    rw [div_pow,hsden],add_div]
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply add_le_add _ hsmall
  exact hv'.trans_eq he

private theorem one_excess_second {τ K : ℝ} {f : ℝ → ℝ} (hf : LogLip f K)
    (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (∫ u, excess f τ u^2 ∂uniformCoin) ≤ 2*τ*K^2 := by
  have hi := (hf.excess_lp hτ.1 hτ.2).integrable_sq
  have hj := logExcess_sq hτ.1 hτ.2
  calc
    _ ≤ ∫ u, K^2*logExcess τ u^2 ∂uniformCoin := by
      apply integral_mono_ae hi (hj.1.const_mul _)
      filter_upwards [coin_interior] with u hu
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_max_right _ _) (hf.truncate hu.1 hτ.1) _
    _ = _ := by rw [integral_const_mul,hj.2]; ring

theorem Zone.midpoint_variance_crude (z : Zone n ε t) (hf : LogLip f (6/t)) (hg : LogLip g (6/t)) :
    variance (tailMidpoint (ranks t ε) f g) (uniformSample n) ≤
      49 / ((ranks t ε:ℝ)*t^2) := by
  let k : ℝ := ranks t ε
  let τ := cutoff t ε n
  have ht := z.tp
  have hk : 0 < k := z.cut.kp
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ⟨z.tau_pos,z.cut.upper⟩
  have hv := midpointProxy_variance_le z.cut (z.tau_small.trans (by norm_num)) hf hg
  have hR : variance (midpointProxy (ranks t ε) τ f g) (uniformSample n) ≤ 36/(k*t^2) := by
    apply hv.trans
    calc
      _ ≤ (n/(4*k^2))*((2*τ*(6/t)^2)+(2*τ*(6/t)^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (one_excess_second hf hτ) (one_excess_second hg hτ))
          (by positivity)
      _ = 36/(k*t^2) := by
        have hs : k = n*τ := z.cut.size
        calc
          _ = (36*(n*τ))/(k^2*t^2) := by field_simp; ring
          _ = _ := by rw [← hs]; field_simp
  apply (z.midpoint_variance_scale hf hg (by norm_num) hR).trans
  have ha : 36/t ≤ 1 := (div_le_one ht).mpr (by linarith [z.big])
  have hs : sqrt (36:ℝ) = 6 := by
    rw [show (36:ℝ) = 6^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
  rw [hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd := pow_le_pow_left₀ (show 0 ≤ 6+36/t by positivity)
    (show 6+36/t ≤ 7 by linarith only [ha]) 2
  norm_num at hd
  exact hd

end Ranks
end
end V8.RealModel

