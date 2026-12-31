import V8Math.GreenTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {F : ℂ → ℂ} {f : ℝ → ℂ} {q : ℝ}

def greenMass (F : ℂ → ℂ) (q : ℝ) (w : ℂ) :=
  diskDensity F q w * laplaceTail q ‖w‖

theorem greenMass_meas (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Measurable (greenMass F q) :=
  (diskDensity_cont h hq).measurable.mul ((laplaceTail_meas q).comp measurable_norm)

theorem greenMass_polar_eq (F : ℂ → ℂ) (q : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ θ, polarKernel (greenMass F q) (r,θ) ∂angles) =
      r * circleEnergy F q r * laplaceTail q r := by
  have h (θ : ℝ) : ‖planePoint r θ‖ = r := by
    rw [planePoint,norm_mul,phaseVector_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
  simp only [polarKernel,greenMass,h,angles,integral_const_mul,integral_mul_const,
    circleEnergy,angleIntegral_eq,mul_assoc]

theorem greenMass_integral (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    Integrable (greenMass (capEntire f) q) volume ∧
    capPhi f q-1 = q^2/π * ∫ z, greenMass (capEntire f) q z := by
  let F := capEntire f
  have hF := capEntire_differentiable hf
  have hme := greenMass_meas hF hq
  have hc := diskDensity_cont hF hq
  let g := polarKernel (greenMass F q)
  have mg : Measurable g := measurable_fst.mul (hme.comp planePoint_cont.measurable)
  have hp : ∀ᵐ r ∂positiveAxis, 0 < r := ae_restrict_mem measurableSet_Ioi
  obtain ⟨hi,he⟩ := green_tail_radial hq hf hm
  have hs : (fun r => ∫ θ, g (r,θ) ∂angles) =ᵐ[positiveAxis]
      fun r => r*circleEnergy F q r*laplaceTail q r := hp.mono fun _ hr => greenMass_polar_eq F q hr
  have hg : Integrable g (positiveAxis.prod angles) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hp] with r hr
      have hcont : Continuous (fun θ => diskDensity F q (planePoint r θ)) :=
        radial_section_cont (g := fun t θ => diskDensity F q (planePoint t θ))
          (hc.comp planePoint_cont) r
      have e (θ : ℝ) : g (r,θ) = r*(diskDensity F q (planePoint r θ)*laplaceTail q r) := by
        have h : ‖planePoint r θ‖ = r := by
          rw [planePoint,norm_mul,phaseVector_norm,mul_one,Complex.norm_real,
            Real.norm_eq_abs,abs_of_pos hr]
        simp only [g,polarKernel,greenMass,h]
      simp_rw [e]
      exact ((hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _).const_mul _
    · apply (hi.congr hs.symm).congr
      filter_upwards [hp] with r hr
      apply integral_congr_ae
      exact ae_of_all _ fun θ => (Real.norm_of_nonneg (show 0 ≤ g (r,θ) from
        mul_nonneg hr.le (mul_nonneg (diskDensity_nonneg _ _ _) (laplaceTail_nonneg _ _)))).symm
  refine ⟨(polar_kernel_iff hme).mp hg,he.trans ?_⟩
  exact congrArg (fun y => q^2/π*y)
    ((integral_congr_ae hs.symm).trans ((integral_prod _ hg).symm.trans (polar_kernel_integral _)))

/-- The Green integral identity for real q at least two. The point z=0
    has zero area. The inner integral is a Bochner integral on the open ray. -/
theorem cap_green (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    (capPhi f q-1)/q^2 =
      (∫ z : ℂ, ∫ y in Ioi (1:ℝ), ‖deriv (scalarTransform f) z‖^2 *
        ‖1+scalarTransform f z‖^(2*q-2) * (Real.exp (-q*y*‖z‖^2)/y)) / π := by
  have he (z : ℂ) : greenMass (capEntire f) q z =
      ∫ y in Ioi (1:ℝ), ‖deriv (scalarTransform f) z‖^2 *
        ‖1+scalarTransform f z‖^(2*q-2) * (Real.exp (-q*y*‖z‖^2)/y) := by
    have hd : deriv (capEntire f) z = deriv (scalarTransform f) z :=
      (((scalarTransform_differentiable hf z).hasDerivAt).const_add 1).deriv
    rw [greenMass,diskDensity,hd,integral_const_mul,← Real.rpow_natCast_mul (norm_nonneg _)]
    rw [show (2:ℕ) * (q-1) = 2*q-2 by norm_num; ring]
    rfl
  rw [(greenMass_integral hq hf hm).2]
  simp_rw [he]
  have h0 : 0 < q := by linarith
  field_simp

end
end V8.RealModel
