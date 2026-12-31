import V8Math.OrderJointDensity
import V8Math.OrderBetaPowers

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Real
set_option autoImplicit false
set_option maxHeartbeats 580000

namespace V8.RealModel.Ranks
noncomputable section

private theorem rawBeta_with_power (u v q : ℕ) :
    (∫ z in (0:ℝ)..1, z^q*z^u*(1-z)^v) =
      densityPower (u+v) u q * (∫ z in (0:ℝ)..1, z^u*(1-z)^v) := by
  let c : ℝ := ((u+v:ℕ):ℝ)+1
  let d : ℝ := ((u+v).choose u:ℝ)
  have hp : 0 < c*d := mul_pos (by unfold c; positivity)
    (by unfold d; exact_mod_cast Nat.choose_pos (show u ≤ u+v by omega))
  have he (p : ℕ) :
      densityPower (u+v) u p = c*d*(∫ z in (0:ℝ)..1, z^p*z^u*(1-z)^v) := by
    unfold densityPower
    rw [uniform_interval,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    unfold density binWeight c d
    rw [show u+v-u = v by omega]
    ring
  have h0 := he 0
  simp only [pow_zero,one_mul,densityPower] at h0
  rw [density_mass u (show u ≤ u+v by omega)] at h0
  apply (mul_left_cancel₀ hp.ne')
  rw [← he q]
  linear_combination densityPower (u+v) u q * h0

private theorem mirror_tail_interval (x : ℝ) :
    MeasurePreserving (fun z : ℝ => 1-z) ((volume : Measure ℝ).restrict (Ioc 0 (1-x)))
      (volume.restrict (Ioc x 1)) := by
  have hPre : (fun z : ℝ => 1-z) ⁻¹' Ioc x 1 = Ico 0 (1-x) := by
    ext z
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Ioc (a := x) (b := 1))
  rw [hPre,Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
  exact h

private theorem jointPivotDensity_integral_scaled {n r s q : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫ y, (1-y)^q*jointPivotDensity n r s x y ∂uniformCoin) =
      (twoRankCoefficient n r s:ℝ)*x^r*(1-x)^((s-r)+(n-s)+q+1)*
        (∫ z in (0:ℝ)..1, z^q*z^(n-s)*(1-z)^(s-r)) := by
  let e (y : ℝ) := (1-y)^q*((twoRankCoefficient n r s:ℝ)*x^r*(y-x)^(s-r)*(1-y)^(n-s))
  have mE : Measurable e := by unfold e; fun_prop
  have hE (y : ℝ) : (1-y)^q*jointPivotDensity n r s x y =
      (Ioi x).indicator e y := by
    by_cases hxy : x < y <;> simp [jointPivotDensity,e,indicator,hxy]
  simp_rw [hE]
  rw [uniform_interval,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    show Ioi x ∩ Ioc 0 1 = Ioc x 1 by
      ext y
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,hx.1.trans h.1,h.2⟩,
    preserved_integral (mirror_tail_interval x) mE]
  have hΔ : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
  rw [← intervalIntegral.integral_of_le hΔ]
  have hs : (∫ z in (0:ℝ)..(1-x), e (1-z)) =
      (1-x) • (∫ w in (0:ℝ)..1, e (1-(1-x)*w)) := by
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (fun z => e (1-z)) (a := (0:ℝ)) (b := 1) (1-x)).symm
  rw [hs,smul_eq_mul]
  have hsc (z : ℝ) : e (1-(1-x)*z) =
      ((twoRankCoefficient n r s:ℝ)*x^r*(1-x)^((s-r)+(n-s)+q))*(z^q*z^(n-s)*(1-z)^(s-r)) := by
    unfold e
    rw [show 1-(1-(1-x)*z) = (1-x)*z by ring,
      show 1-(1-x)*z-x = (1-x)*(1-z) by ring]
    simp only [mul_pow,pow_add]
    ring
  simp_rw [hsc,intervalIntegral.integral_const_mul,pow_succ']
  ring

theorem jointPivotDensity_power {n r s q : ℕ} (hrs : r ≤ s) (hsn : s ≤ n)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫ y, (1-y)^q*jointPivotDensity n r s x y ∂uniformCoin) =
      densityPower (n-r) (n-s) q * (1-x)^q * (∫ y, jointPivotDensity n r s x y ∂uniformCoin) := by
  have he := jointPivotDensity_integral_scaled (n := n) (r := r) (s := s) (q := 0) hx
  simp only [pow_zero,one_mul,add_zero] at he
  rw [jointPivotDensity_integral_scaled hx,he,rawBeta_with_power]
  rw [show n-s+(s-r)=n-r by omega]
  simp only [pow_add,pow_one]
  ring

end
end V8.RealModel.Ranks
