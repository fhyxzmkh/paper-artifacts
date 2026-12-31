import V8Math.QuadOutside

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadMajor (t r : ℝ) := quadEnvelope (r+quadOffset t)*phi (r+quadOffset t)

theorem quad_major_int (t : ℝ) : Integrable (quadMajor t) := by
  have he := (measurePreserving_add_right volume (quadOffset t)).integrable_comp_of_integrable
    (gaussian_integrable_density quad_envelope.int)
  simpa only [Function.comp_def,quadMajor] using! he

theorem quad_major_cost (t : ℝ) : (∫ r, quadMajor t r) ≤ 2/10^16 := by
  have h := quad_envelope.bound
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),
    ← integral_add_right_eq_self _ (quadOffset t)] at h
  simpa only [quadMajor,phi,smul_eq_mul,mul_comm (gaussianPDFReal _ _ _) _] using! h

theorem quad_major_nonneg (t r : ℝ) : 0 ≤ quadMajor t r :=
  mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (halfSquare_nonneg _ _) (halfSquare_nonneg _ _))) (phi_pos _).le

def quadTrunc (j : ℕ) (t : ℝ) := ∫ r in (-10:ℝ)..10, quadIntegrand j t r

theorem quad_truncate {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ} (ht : |t| ≤ 0.022) :
    |(∫ r, quadIntegrand j t r)-quadTrunc j t| ≤ 2/10^16 := by
  let S := Ioc (-10:ℝ) 10
  have hi := quad_integrand_int hj ht
  have hm : MeasurableSet S := measurableSet_Ioc
  rw [quadTrunc,intervalIntegral.integral_of_le (by norm_num : (-10:ℝ) ≤ 10),
    ← integral_add_compl hm hi,add_sub_cancel_left,← integral_indicator hm.compl]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono (hi.indicator hm.compl).abs (quad_major_int t) ?_).trans (quad_major_cost t)
  intro r
  change |Sᶜ.indicator (quadIntegrand j t) r| ≤ _
  by_cases h : r ∈ S
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),abs_zero]
    exact quad_major_nonneg _ _
  rw [indicator_of_mem (mem_compl h),quadIntegrand,mul_div_assoc,abs_mul,
    abs_of_pos (phi_pos _),quadMajor,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  apply quad_outside hj ht
  rw [add_sub_cancel_right]
  exact not_lt.mp (fun ha => h ⟨(abs_lt.mp ha).1,(abs_lt.mp ha).2.le⟩)

theorem quad_omitted {z : ℝ} (hz : |z| ≤ 2.25) :
    |millA signStep z-quadTrunc 1 (millUnit*z)| < 1/10^15 ∧
    |millB2 signStep z-quadTrunc 2 (millUnit*z)| < 1/10^15 := by
  rw [(quad_original hz).1,(quad_original hz).2]
  exact ⟨(quad_truncate (Or.inl rfl) (mill_shift_small hz)).trans_lt (by norm_num),
         (quad_truncate (Or.inr rfl) (mill_shift_small hz)).trans_lt (by norm_num)⟩

end
end V8.RealModel
