import V8Math.SlideEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a v y ε : ℝ}

theorem slideEnvelope_point {x : ℝ} (hx : 10 < |x|) (hy : |y| ≤ 0.03)
    (ha : |a| ≤ 3) (hv : v ∈ Icc (0:ℝ) 1) :
    phi x * (parityWeight y x * pairG a v x^2) ≤ slideEnvelope x + slideEnvelope (-x) := by
  have he : phi x = phi |x| := by rw [phi_eq,phi_eq |x|,sq_abs]
  have h1 : pairG a v x^2 ≤ (20*|x|^3)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pairG_tail ha hv hx.le) 2
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (parityWeight_upper hy _) h1
    (sq_nonneg _) (Real.exp_pos _).le) (phi_pos _).le).trans ((slideEnvelope_large hx).trans ?_)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (slideEnvelope_nonneg _)
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (slideEnvelope_nonneg _)

theorem parityWeight_nonneg (y x : ℝ) : 0 ≤ parityWeight y x :=
  mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

theorem parity_weighted_point (x : ℝ) (hy : |y| ≤ 0.03)
    (ha : |a| ≤ 3) (hv : v ∈ Icc (0:ℝ) 1) :
    phi x * (parityWeight y x * pairG a v x^2) ≤
      1.047*(pairG a v x^2*phi x) + (slideEnvelope x + slideEnvelope (-x)) := by
  by_cases hx : |x| ≤ 10
  · apply le_add_of_le_of_nonneg _
      (add_nonneg (slideEnvelope_nonneg _) (slideEnvelope_nonneg _))
    rw [mul_comm (phi x),mul_assoc]
    exact mul_le_mul_of_nonneg_right (small_parityWeight hy hx)
      (mul_nonneg (sq_nonneg _) (phi_pos _).le)
  · exact (slideEnvelope_point (lt_of_not_ge hx) hy ha hv).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (phi_pos _).le)))

theorem slide_energy (hy : |y| ≤ 0.03) (ha : |a| ≤ 3) (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ x, tiltTranslate y (pairG a v) x^2 ∂standardG) ≤
      1.047*pairGramPoly a v+1/10^12 := by
  have hn : Integrable (fun x => slideEnvelope (-x)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      slideEnvelope_integrable
  have he : (∫ x, slideEnvelope (-x)) = slideBase/9.3 := by
    have hm := Measure.integral_comp_mul_left slideEnvelope (-1)
    simpa only [neg_one_mul,inv_neg,inv_one,abs_neg,abs_one,one_smul,slideEnvelope_mass] using hm
  have hi := gaussian_integrable_density ((moments_pairG a v).int_pow 2)
  have hj : Integrable (fun x => slideEnvelope x+slideEnvelope (-x)) :=
    slideEnvelope_integrable.add hn
  have hk : Integrable (fun x => 1.047*(pairG a v x^2*phi x)+
      (slideEnvelope x+slideEnvelope (-x))) := (hi.const_mul _).add hj
  have hh : (∫ x, pairG a v x^2 * phi x) = pairGramPoly a v := by
    rw [← pairGramPoly_eq,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [tiltTranslate_odd_square (moments_pairG a v) (pairG_odd a v) y,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ x, phi x * (parityWeight y x * pairG a v x^2)) ≤ _
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (phi_pos x).le
    (mul_nonneg (parityWeight_nonneg y x) (sq_nonneg _))) hk
    (ae_of_all _ fun x => parity_weighted_point x hy ha hv)).trans ?_
  rw [integral_add (hi.const_mul _) hj,integral_const_mul,hh,
    integral_add slideEnvelope_integrable hn,slideEnvelope_mass,he]
  exact add_le_add le_rfl slideBase_small.le

theorem slideTerm_lp (a ε t : ℝ) : MemLp (slideTerm a ε t) 2 standardG := by
  rw [funext (slideTerm_eq a ε t)]
  exact (moments_pairG _ _).tilt_lp _

theorem slideTerm_energy (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, slideTerm a ε t x^2 ∂standardG) ≤ 1.047*pairGramPoly a (1-t)+1/10^12 := by
  simp_rw [slideTerm_eq]
  refine slide_energy ?_ ha ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg he.1,abs_of_nonneg ht.1]
  exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) he.1) ht.2).trans
    (mul_le_mul ha he.2 he.1 (by norm_num))).trans (by norm_num)

end
end V8.RealModel
