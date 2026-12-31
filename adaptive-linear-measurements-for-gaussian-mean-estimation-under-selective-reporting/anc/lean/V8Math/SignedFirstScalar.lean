import V8Math.AbsoluteSlope
import V8Math.SignedCoordinate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedFirstKernel (p x : ℝ) :=
  1-Real.exp (-p^2*x^2/(2*(1-p^2)))/((1-p^2)*√(1-p^2))

theorem signedFirstKernel_range {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (x : ℝ) :
    signedFirstKernel p x ∈ Icc (1-1/((1-p^2)*√(1-p^2))) 1 := by
  have h : 0 < 1-p^2 := by nlinarith only [mul_pos (sub_pos.mpr hp') (by linarith : 0 < 1+p)]
  have hc : 0 < (1-p^2)*√(1-p^2) := by positivity
  have hn : Real.exp (-p^2*x^2/(2*(1-p^2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [mul_nonneg (sq_nonneg p) (sq_nonneg x)]) (by positivity))
  constructor
  · exact sub_le_sub_left (div_le_div_of_nonneg_right hn hc.le) 1
  · exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hc.le)

private theorem signed_first_kernel_integrable {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {h : ℝ → ℝ} (hh : BandShape h) :
      Integrable (fun x => x*signedFirstKernel p x*h x) standardG := by
  have hB : UniformBound (signedFirstKernel p) := by
    refine ⟨1+|1-1/((1-p^2)*√(1-p^2))|,by positivity,fun x => ?_⟩
    obtain ⟨hl,hu⟩ := signedFirstKernel_range hp hp' x
    exact abs_le.mpr ⟨by linarith only [hl,neg_abs_le (1-1/((1-p^2)*√(1-p^2)))],
      hu.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  have hm : Measurable (signedFirstKernel p) := by unfold signedFirstKernel; fun_prop
  exact hh.uniform.mul_integrable hh.meas
    (hB.mul_integrable hm (standardG_memLp.integrable (by norm_num)))

theorem signed_first_sign_integral {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    (∫ x, x*signedFirstKernel p x*signStep x ∂standardG) =
      capBiasUnit*(1-1/√(1-p^2)) := by
  let q := 1-p^2
  let f := fun x : ℝ => Real.exp (-p^2*x^2/(2*q))
  have hq : 0 < q := by
    unfold q
    nlinarith only [mul_pos (sub_pos.mpr hp') (by linarith : 0 < 1+p)]
  have hB : UniformBound f := by
    refine ⟨1,zero_le_one,fun x => ?_⟩
    rw [show f x = Real.exp (-p^2*x^2/(2*q)) from rfl,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [mul_nonneg (sq_nonneg p) (sq_nonneg x)])
      (by positivity)
  have hm : Measurable f := by unfold f; fun_prop
  have hi : Integrable (fun x => |x| * f x) standardG :=
    hB.mul_integrable hm (standardG_memLp.integrable (by norm_num)).abs
  have hf : (∫ x, |x| * f x ∂standardG) = capBiasUnit*q := by
    have hv := absolute_dilation (inv_pos.mpr hq)
    have he (x : ℝ) : f x = Real.exp ((1-q⁻¹)*x^2/2) := by
      unfold f
      congr 1
      field_simp
      unfold q
      ring
    simp_rw [he]
    rw [hv,div_inv_eq_mul]
  have he (x : ℝ) : x*signedFirstKernel p x*signStep x =
      |x| - (|x| * f x)/(q*√q) := by
    unfold signedFirstKernel
    change x * (1-f x/(q*√q)) * signStep x = _
    rw [show x*(1-f x/(q*√q))*signStep x = (x*signStep x)*(1-f x/(q*√q)) by ring,
      sign_abs_identity]
    ring
  simp_rw [he]
  rw [integral_sub (standardG_memLp.integrable (by norm_num)).abs (hi.div_const _),
    integral_div,standardG_abs,hf]
  change capBiasUnit-capBiasUnit*q/(q*√q) = capBiasUnit*(1-1/√q)
  field_simp

theorem signed_first_defect_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ x, x*signedFirstKernel p x*h x ∂standardG) ≤
      capBiasUnit*(1-1/√(1-p^2)) +
        (1/((1-p^2)*√(1-p^2))-1)*capBiasUnit*(1-shapeBias h) := by
  let C := 1/((1-p^2)*√(1-p^2))-1
  have hx := signed_first_kernel_integrable hp hp' hh
  have hy := signed_first_kernel_integrable hp hp' sign_shape
  have hd := hh.delta_weight.mul_integrable hh.delta_meas (standardG_memLp.integrable (by norm_num)).abs
  have he (x : ℝ) : x*signedFirstKernel p x*h x ≤
      x*signedFirstKernel p x*signStep x+C*(|x| * |h x-signStep x|) := by
    have hk := (signedFirstKernel_range hp hp' x).1
    have hd' : x*(h x-signStep x) = -(|x| * |h x-signStep x|) := by
      rw [hh.delta_identity,← sign_abs_identity]
      ring
    have hh' : -C ≤ signedFirstKernel p x := by
      unfold C
      linarith only [hk]
    have hz := mul_le_mul_of_nonneg_right hh' (mul_nonneg (abs_nonneg x) (abs_nonneg (h x-signStep x)))
    calc
      _ = x*signedFirstKernel p x*signStep x+signedFirstKernel p x*(x*(h x-signStep x)) := by ring
      _ ≤ _ := by rw [hd']; linarith only [hz]
  calc
    _ ≤ ∫ x, (x*signedFirstKernel p x*signStep x+C*(|x| * |h x-signStep x|)) ∂standardG :=
      integral_mono hx (hy.add (hd.const_mul _)) he
    _ = _ := by
      rw [integral_add hy (hd.const_mul _),integral_const_mul,hh.delta_first,signed_first_sign_integral hp hp']
      unfold C
      ring

theorem signed_degree_one (h : ℝ → ℝ) (x : Fin 4 → ℝ) :
    signedDegree h 1 x = ∑ i, h (x i) := by
  classical
  simp [signedDegree,Finset.powersetCard_one,signedInteraction]

theorem signed_first_coeff_formula (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) (ha : rowRead a a = 1) (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p) (hd : 0 ≤ d) (hv : (∑ i, v i) = √d)
    {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ z, signedWeightedTotal a v d p z*signedDegree h 1 z ∂gaussianRows (Fin 4)) =
      (capBiasUnit*d)*(∫ x, x*signedFirstKernel p x*h x ∂standardG) := by
  let L := ∫ x, x*signedFirstKernel p x*h x ∂standardG
  have hf (i : Fin 4) :
      Integrable (fun z => signedWeightedTotal a v d p z*h (z i)) (gaussianRows (Fin 4)) := by
    have hb : UniformBound (fun z : Fin 4 → ℝ => h (z i)) := ⟨1,zero_le_one,fun _ => hh.bound _⟩
    exact hb.mul_integrable (hh.meas.comp (measurable_pi_apply _)) (signed_weighted_total_integrable a v hp)
  simp_rw [signed_degree_one,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  have he (i : Fin 4) :
      (∫ z, signedWeightedTotal a v d p z*h (z i) ∂gaussianRows (Fin 4)) =
        capBiasUnit*√d*v i*L :=
    signed_weighted_total_coordinate i a v hp ha hav (hact i) hh
  simp_rw [he]
  rw [← Finset.sum_mul,← Finset.mul_sum,hv]
  have hsd : √d*√d = d := Real.mul_self_sqrt hd
  rw [mul_assoc capBiasUnit,hsd]

theorem signed_first_reference (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) (ha : rowRead a a = 1) (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p) (hd : 0 ≤ d) (hv : (∑ i, v i) = √d) :
    (∫ z, signedWeightedTotal a v d p z*signedDegree signStep 1 z ∂gaussianRows (Fin 4)) =
      -signedWeightVariance d p := by
  rw [signed_first_coeff_formula a v hp ha hav hact hd hv sign_shape,
    signed_first_sign_integral hp.1 (hp.2.trans_lt (by norm_num)),signed_weight_variance_formula hd]
  rw [show capBiasUnit*d*(capBiasUnit*(1-1/√(1-p^2))) =
      capBiasUnit^2*d*(1-1/√(1-p^2)) by ring,
    show capBiasUnit^2 = 2/π from Real.sq_sqrt (by positivity)]
  ring

theorem signed_first_coeff_bound (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) (ha : rowRead a a = 1) (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p) (hd : 0 ≤ d) (hv : (∑ i, v i) = √d)
    {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ z, signedWeightedTotal a v d p z*signedDegree h 1 z ∂gaussianRows (Fin 4)) ≤
      -signedWeightVariance d p +
        (capBiasUnit*√d)^2*(1/((1-p^2)*√(1-p^2))-1)*(1-shapeBias h) := by
  rw [signed_first_coeff_formula a v hp ha hav hact hd hv hh]
  refine (mul_le_mul_of_nonneg_left
    (signed_first_defect_bound hp.1 (hp.2.trans_lt (by norm_num)) hh)
    (mul_nonneg biasUnit_pos.le hd)).trans ?_
  apply le_of_eq
  calc
    _ = capBiasUnit^2*d*(1-1/√(1-p^2)) +
        capBiasUnit^2*d*(1/((1-p^2)*√(1-p^2))-1)*(1-shapeBias h) := by ring
    _ = _ := by
      rw [signed_weight_variance_formula hd,mul_pow,Real.sq_sqrt hd,
        show capBiasUnit^2 = 2/π from Real.sq_sqrt (by positivity)]
      ring

end
end V8.RealModel
