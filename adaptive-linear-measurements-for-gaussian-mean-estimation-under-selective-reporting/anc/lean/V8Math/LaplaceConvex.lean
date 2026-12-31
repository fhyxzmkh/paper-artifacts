import V8Math.WeightedIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k l q a b t : ℝ}

theorem laplaceTail_integrable (hq : 2 ≤ q) (ht : 0 < t) :
    IntegrableOn (fun y => Real.exp (-q*y*t^2)/y) (Ioi (1:ℝ)) := by
  have hq' : 0 < q := by linarith
  have hi := integrableOn_exp_mul_Ioi (show -q*t^2 < 0 from
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq') (by positivity)) 1
  apply hi.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with y hy
  have hy' : 1 < y := hy
  have h0 : 0 < y := by linarith
  simp only [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le h0.le)]
  rw [show -q*t^2*y = -q*y*t^2 by ring]
  exact div_le_self (Real.exp_pos _).le hy'.le

theorem laplaceTail_interpolate (hk : 2 ≤ k) (hl : 2 ≤ l) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    laplaceTail (a*k+b*l) t ≤ laplaceTail k t ^ a * laplaceTail l t ^ b := by
  have hq : 2 ≤ a*k+b*l := by nlinarith
  have hp : ∀ᵐ y ∂volume.restrict (Ioi (1:ℝ)), 0 < y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => zero_lt_one.trans hy
  apply weighted_integral ha hb hab (laplaceTail_integrable hk ht)
    (laplaceTail_integrable hl ht) (laplaceTail_integrable hq ht)
    (hp.mono fun _ hy => div_nonneg (Real.exp_pos _).le hy.le)
    (hp.mono fun _ hy => div_nonneg (Real.exp_pos _).le hy.le)
  filter_upwards [hp] with y hy
  rw [Real.div_rpow (Real.exp_pos _).le hy.le,Real.div_rpow (Real.exp_pos _).le hy.le,
    div_mul_div_comm,← Real.rpow_add hy,hab,Real.rpow_one,← Real.exp_mul,← Real.exp_mul,
    ← Real.exp_add,show -(a*k+b*l)*y*t^2 = -k*y*t^2*a+ -l*y*t^2*b by ring]

theorem diskDensity_interpolate (F : ℂ → ℂ) (z : ℂ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    diskDensity F (a*k+b*l) z = diskDensity F k z ^ a * diskDensity F l z ^ b := by
  have he : a*k+b*l-1 = (k-1)*a+(l-1)*b := by linarith
  simp only [diskDensity]
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _),
    Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _),mul_mul_mul_comm _ _ _ _,
    ← Real.rpow_add_of_nonneg (sq_nonneg _) ha.le hb.le,hab,Real.rpow_one,
    ← Real.rpow_mul (sq_nonneg _),← Real.rpow_mul (sq_nonneg _),
    ← Real.rpow_add_of_nonneg (sq_nonneg _) (mul_nonneg (by linarith) ha.le)
      (mul_nonneg (by linarith) hb.le),he]

theorem greenMass_interpolate (F : ℂ → ℂ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    ∀ᵐ z ∂volume, greenMass F (a*k+b*l) z ≤ greenMass F k z ^ a * greenMass F l z ^ b := by
  filter_upwards [volume.ae_ne (0:ℂ)] with z hz
  simp only [greenMass]
  rw [Real.mul_rpow (diskDensity_nonneg _ _ _) (laplaceTail_nonneg _ _),
    Real.mul_rpow (diskDensity_nonneg _ _ _) (laplaceTail_nonneg _ _),mul_mul_mul_comm _ _ _ _,
    ← diskDensity_interpolate F z hk hl ha hb hab]
  exact mul_le_mul_of_nonneg_left
    (laplaceTail_interpolate hk hl (norm_pos_iff.mpr hz) ha hb hab) (diskDensity_nonneg _ _ _)

end
end V8.RealModel
