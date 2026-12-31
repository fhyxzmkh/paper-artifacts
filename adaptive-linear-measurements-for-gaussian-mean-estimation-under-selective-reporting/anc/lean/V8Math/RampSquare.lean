import V8Math.TailNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {c : ℝ}

theorem ramp_mass (hc : 0 ≤ c) :
    (∫ a in Icc (0:ℝ) c, (c-a)) = c^2/2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_sub (intervalIntegrable_const) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

theorem ramp_square (hc : 0 < c) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ a in Icc (0:ℝ) c, (c-a)*g a)^2 ≤
      (c^2/2)*(∫ a in Icc (0:ℝ) c, (c-a)*g a^2) := by
  let w := fun a : ℝ => c-a
  let V := c^2/2
  let b := (∫ a in Icc (0:ℝ) c, w a*g a)
  have hw : IntegrableOn w (Icc 0 c) := (continuous_const.sub continuous_id).integrableOn_Icc
  have hi : IntegrableOn (fun a => w a*g a) (Icc 0 c) :=
    ((continuous_const.sub continuous_id).mul hg).integrableOn_Icc
  have hi' : IntegrableOn (fun a => w a*g a^2) (Icc 0 c) :=
    ((continuous_const.sub continuous_id).mul (hg.pow 2)).integrableOn_Icc
  have hV : 0 < V := by unfold V;positivity
  have ht : ∀ a ∈ Icc (0:ℝ) c,
      2*b*V*(w a*g a) - b^2*w a ≤ V^2*(w a*g a^2) := by
    intro a ha
    have ha' : 0 ≤ w a := sub_nonneg.mpr ha.2
    linarith only [mul_nonneg ha' (sq_nonneg (V*g a-b))]
  have hm := setIntegral_mono_on
    (show IntegrableOn (fun a => 2*b*V*(w a*g a) - b^2*w a) (Icc 0 c) volume from
      (hi.const_mul (2*b*V)).sub (hw.const_mul (b^2))) (hi'.const_mul (V^2)) measurableSet_Icc ht
  rw [integral_sub (hi.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at hm
  have he : (∫ a in Icc 0 c, w a) = V := ramp_mass hc.le
  rw [he] at hm
  change 2*b*V*b-b^2*V ≤ V^2*(∫ a in Icc 0 c, w a*g a^2) at hm
  change b^2 ≤ V*(∫ a in Icc 0 c, w a*g a^2)
  apply le_of_mul_le_mul_left _ hV
  linarith only [hm]

end
end V8.RealModel
