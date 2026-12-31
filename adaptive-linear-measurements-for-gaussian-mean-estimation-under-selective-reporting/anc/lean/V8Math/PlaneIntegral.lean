import V8Math.PlanePower
import V8Math.TriangleSwap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem planePoint_polar (p : ℝ × ℝ) : Complex.polarCoord.symm p = planePoint p.1 p.2 := by
  simp only [Complex.polarCoord_symm_apply,planePoint,phaseVector,Complex.exp_mul_I,
    Complex.ofReal_cos,Complex.ofReal_sin]

abbrev angles := (volume : Measure ℝ).restrict (Ioo (-π) π)

def polarKernel (f : ℂ → ℝ) (p : ℝ × ℝ) := p.1*f (planePoint p.1 p.2)

theorem polar_target_set : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl

theorem polar_kernel_integral (f : ℂ → ℝ) :
    (∫ p, polarKernel f p ∂positiveAxis.prod angles) = ∫ z, f z := by
  have he := Complex.integral_comp_polarCoord_symm f
  simp only [polar_target_set,Measure.volume_eq_prod,← Measure.prod_restrict,planePoint_polar,smul_eq_mul] at he
  exact he

theorem polar_kernel_iff {f : ℂ → ℝ} (hm : Measurable f) :
    Integrable (polarKernel f) (positiveAxis.prod angles) ↔ Integrable f := by
  have hk : Measurable (polarKernel f) :=
    measurable_fst.mul (hm.comp planePoint_cont.measurable)
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
  rw [polar_target_set,Measure.volume_eq_prod] at he
  have eq : (∫⁻ p, ‖polarKernel f p‖ₑ ∂positiveAxis.prod angles) = ∫⁻ z, ‖f z‖ₑ := by
    rw [positiveAxis,angles,Measure.prod_restrict]
    refine Eq.trans (lintegral_congr_ae ?_) he
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rw [polarKernel,eNorm_mul,Real.eNorm_eq_ofReal (le_of_lt hp.1),planePoint_polar,smul_eq_mul]
  simp only [Integrable,HasFiniteIntegral,eq,hk.aestronglyMeasurable,hm.aestronglyMeasurable,
    true_and]

theorem radial_integral {f : ℂ → ℝ} (hm : Measurable f) (hi : Integrable f) :
    Integrable (fun r => r*angleIntegral (fun θ => f (planePoint r θ))) positiveAxis ∧
    (∫ z, f z) = ∫ r, r*angleIntegral (fun θ => f (planePoint r θ)) ∂positiveAxis := by
  have h := (polar_kernel_iff hm).mpr hi
  have e (r) : (∫ θ, polarKernel f (r,θ) ∂angles) =
      r*angleIntegral (fun θ => f (planePoint r θ)) := by
    rw [angleIntegral_eq]
    simp only [polarKernel,angles,integral_const_mul]
  have hi' := h.integral_prod_left
  have he := (polar_kernel_integral f).symm.trans (integral_prod _ h)
  simp_rw [e] at hi' he
  exact ⟨hi',he⟩

theorem capPhi_plane {q : ℝ} (hq : 0 < q) {f : ℝ → ℂ} (hf : MemLp f 2 standardG) :
    capPhi f q = ∫ z, planeMass (capEntire f) q z := by
  let g := fun z => ‖capEntire f z‖^(2*q)
  have hm : Measurable g := (capEntire_differentiable hf).continuous.measurable.norm.pow_const _
  have hd := complexG_density hq
  change (∫ z, g (z/(√q:ℂ)) ∂complexG) = _
  rw [← integral_map (φ := fun z : ℂ => z/(√q:ℂ)) (by fun_prop) hm.aestronglyMeasurable,
    hd.2.2,integral_withDensity_eq_integral_toReal_smul hd.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [ENNReal.toReal_ofReal (hd.2.1 z),smul_eq_mul]
  exact mul_comm _ _

end
end V8.RealModel
