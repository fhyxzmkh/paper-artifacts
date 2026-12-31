import V8Math.CapInteger
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def planeVariance (q : ℝ) : NNReal := ⟨(halfNoise/√q)^2,sq_nonneg _⟩

def planeDensity (q : ℝ) (w : ℂ) := q/π * Real.exp (-q*‖w‖^2)

theorem planeVariance_value {q : ℝ} (hq : 0 < q) :
    (planeVariance q:ℝ) = 1/(2*q) := by
  change (halfNoise/√q)^2 = _
  rw [div_pow,halfNoise_square,Real.sq_sqrt hq.le]
  ring

theorem planeVariance_pos {q : ℝ} (hq : 0 < q) : 0 < planeVariance q := by
  change 0 < (planeVariance q:ℝ)
  rw [planeVariance_value hq]
  positivity

theorem scaled_plane_preserving (q : ℝ) :
    MeasurePreserving (fun z : ℂ => z/(√q:ℂ)) complexG
      (((gaussianReal 0 (planeVariance q)).prod (gaussianReal 0 (planeVariance q))).map
        Complex.measurableEquivRealProd.symm) := by
  let m : ℝ → ℝ := fun x => (halfNoise/√q)*x
  have hm : MeasurePreserving m standardG (gaussianReal 0 (planeVariance q)) := by
    refine ⟨by unfold m; fun_prop,?_⟩
    rw [standardG,gaussianReal_map_const_mul,mul_zero,mul_one]
    rfl
  have e : (fun z : ℂ => z/(√q:ℂ)) ∘ complexStd =
      Complex.measurableEquivRealProd.symm ∘ Prod.map m m := by
    funext r
    apply Complex.ext <;> simp [complexStd,m] <;> ring
  have hd : Measurable (fun z : ℂ => z/(√q:ℂ)) := by fun_prop
  refine ⟨hd,?_⟩
  rw [complexG,Measure.map_map hd complexStd_meas,e,
    ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable (hm.prod hm).measurable,
    (hm.prod hm).map_eq]

theorem paired_density {q : ℝ} (hq : 0 < q) (w : ℂ) :
    gaussianPDFReal 0 (planeVariance q) w.re * gaussianPDFReal 0 (planeVariance q) w.im =
      planeDensity q w := by
  rw [gaussianPDFReal,gaussianPDFReal,sub_zero,sub_zero,mul_mul_mul_comm,
    ← sq,inv_pow,Real.sq_sqrt (by positivity),← Real.exp_add,planeDensity,
    Complex.sq_norm,Complex.normSq_apply,planeVariance_value hq]
  congr 1
  · field_simp
  · congr 1
    field_simp
    ring

theorem complexG_density {q : ℝ} (hq : 0 < q) :
    ProjectedDensity (fun z : ℂ => z/(√q:ℂ)) complexG volume (planeDensity q) := by
  let v := planeVariance q
  let F := fun r : ℝ × ℝ => gaussianPDFReal 0 v r.1 * gaussianPDFReal 0 v r.2
  have hd : ProjectedDensity id ((gaussianReal 0 v).prod (gaussianReal 0 v)) volume F := by
    refine ⟨by unfold F; fun_prop,fun r => mul_nonneg
      (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),?_⟩
    have hv : v ≠ 0 := (planeVariance_pos hq).ne'
    rw [Measure.map_id,gaussianReal_of_var_ne_zero _ hv,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    apply withDensity_congr_ae
    exact ae_of_all _ fun r => (ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v r.1)
      (q := gaussianPDFReal 0 v r.2)).symm
  have hp := projectedDensity_transfer measurable_id hd _
    (Complex.volume_preserving_equiv_real_prod.symm)
  have he : F ∘ Complex.measurableEquivRealProd = planeDensity q := funext (paired_density hq)
  rw [MeasurableEquiv.symm_symm,he,Function.comp_id] at hp
  exact ⟨hp.1,hp.2.1,(scaled_plane_preserving q).map_eq.trans hp.2.2⟩

end
end V8.RealModel
