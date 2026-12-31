import V8Math.LatentRotation
import V8Math.RawPairDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {M t : ℝ}

def postSample (M t x : ℝ) := M+√(1-t)*x

def postRatio (M t u : ℝ) :=
  (√(1-t))⁻¹ * Real.exp (u^2/2-(u-M)^2/(2*(1-t)))

theorem postSample_meas (M t : ℝ) : Measurable (postSample M t) := by
  unfold postSample;fun_prop

theorem postRatio_meas (M t : ℝ) : Measurable (postRatio M t) := by
  unfold postRatio;fun_prop

theorem postRatio_nonneg (M t u : ℝ) : 0 ≤ postRatio M t u := by
  unfold postRatio;positivity

theorem postSample_law (M : ℝ) (ht : t < 1) :
    standardG.map (postSample M t) = gaussianReal M ⟨1-t,sub_nonneg.mpr ht.le⟩ := by
  let v : NNReal := ⟨1-t,sub_nonneg.mpr ht.le⟩
  change standardG.map ((fun x : ℝ => M+x) ∘ (fun x => √(v:ℝ)*x)) = gaussianReal M v
  rw [← Measure.map_map (show Measurable (fun x : ℝ => M+x) by fun_prop) (standard_scale v).measurable,
    (standard_scale v).map_eq,gaussianReal_map_const_add,zero_add]

theorem postRatio_pdf (M : ℝ) (ht : t < 1) (u : ℝ) :
    gaussianPDFReal M ⟨1-t,sub_nonneg.mpr ht.le⟩ u =
    gaussianPDFReal 0 1 u * postRatio M t u := by
  simp only [gaussianPDFReal,postRatio,NNReal.coe_one,mul_one,sub_zero]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv]
  rw [mul_mul_mul_comm (√(2*π))⁻¹,← Real.exp_add]
  congr 2
  change -(u-M)^2/(2*(1-t)) = -(u^2)/2 + (u^2/2 - (u-M)^2/(2*(1-t)))
  have hp : 0 < 1-t := by linarith
  field_simp
  ring

theorem postRatio_law (M : ℝ) (ht : t < 1) :
    ProjectedDensity (postSample M t) standardG standardG (postRatio M t) := by
  refine ⟨postRatio_meas _ _,postRatio_nonneg _ _,?_⟩
  have h : (⟨1-t,sub_nonneg.mpr ht.le⟩ : NNReal) ≠ 0 :=
    ne_of_gt (show (0:ℝ) < 1-t by linarith)
  rw [postSample_law M ht,standardG,gaussianReal_of_var_ne_zero _ h,
    gaussianReal_of_var_ne_zero _ (one_ne_zero : (1:NNReal) ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (postRatio_meas _ _).ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro u
  change ENNReal.ofReal (gaussianPDFReal M ⟨1-t,sub_nonneg.mpr ht.le⟩ u) =
    ENNReal.ofReal (gaussianPDFReal 0 1 u) * ENNReal.ofReal (postRatio M t u)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),postRatio_pdf M ht]

theorem postRatio_mass (M : ℝ) (ht : t < 1) :
    Integrable (postRatio M t) standardG ∧ (∫ u, postRatio M t u ∂standardG) = 1 := by
  have h := density_change_variables (postSample_meas _ _) (postRatio_law M ht)
    (g := fun _ => 1) measurable_const (integrable_const _)
  simp only [one_mul,Function.comp_def,integral_const,probReal_univ,one_smul] at h
  exact ⟨h.1,h.2.symm⟩

theorem postRatio_bound (M : ℝ) (ht : 0 ≤ t) (hl : t ≤ 1/2) (u : ℝ) :
    postRatio M t u ≤ 2*Real.exp (2*|M*u|) := by
  have hp : 0 < 1-t := by linarith
  have ha : 1/2 ≤ √(1-t) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp.le];linarith
  unfold postRatio
  gcongr
  · rw [inv_le_iff_one_le_mul₀ (by positivity)];linarith
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht (sq_nonneg u),le_abs_self (M*u),
      mul_le_mul_of_nonneg_right hl (abs_nonneg (M*u)),sq_nonneg M]

end
end V8.RealModel
