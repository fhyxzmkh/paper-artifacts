import V8Math.SignalCircle

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem scalarTransform_norm {f : ℝ → ℂ} (hf : MemLp f 2 standardG) :
    (∫ z, ‖scalarTransform f z‖^2 ∂complexG) = ∫ y, ‖f y‖^2 ∂standardG := by
  let A := MeasurableEquiv.funUnique Unit ℝ
  let B := MeasurableEquiv.funUnique Unit ℂ
  have hA : MeasurePreserving A (gaussianRows Unit) standardG :=
    measurePreserving_eval (fun _ : Unit => standardG) ()
  have hB : MeasurePreserving B (complexRows Unit) complexG :=
    measurePreserving_eval (fun _ : Unit => complexG) ()
  have he (z : Unit → ℂ) : scalarTransform f (B z) =
      ∫ y, (f ∘ A) y * shiftProduct z y ∂gaussianRows Unit := by
    rw [scalarTransform,← hA.integral_comp']
    simp only [shiftProduct,Fintype.prod_unique,Function.comp_apply]
    rfl
  rw [← hB.integral_comp',← hA.integral_comp']
  simp_rw [he]
  exact (complex_transform_isometry (hf.comp_measurePreserving hA)).2

theorem scalarTransform_real_norm {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    (∫ z, ‖scalarTransform (fun x => (f x:ℂ)) z‖^2 ∂complexG) =
      ∫ y, f y^2 ∂standardG := by
  have h : MemLp (fun x => (f x:ℂ)) 2 standardG := hf.ofReal
  rw [scalarTransform_norm h]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

def pairRotated (f : ℝ → ℝ) (r : ℝ × ℝ) :=
  f (planeRotate halfNoise halfNoise r).1 * f (planeRotate halfNoise halfNoise r).2
def pairMarginal (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, pairRotated f (x,y) ∂standardG

variable {f : ℝ → ℝ}

theorem pairRotated_lp (hf : MemLp f 2 standardG) :
    MemLp (pairRotated f) 2 (standardG.prod standardG) := by
  have hp : MemLp (fun r : ℝ × ℝ => f r.1 * f r.2) 2 (standardG.prod standardG) := by
    have hi := (hf.integrable (by norm_num)).mul_prod (hf.integrable (by norm_num))
    apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    simp_rw [mul_pow]
    exact hf.integrable_sq.mul_prod hf.integrable_sq
  exact hp.comp_measurePreserving (planeRotate_preserving halfNoise_rotation)

theorem pairMarginal_lp (hf : MemLp f 2 standardG) :
    MemLp (pairMarginal f) 2 standardG := marginalL_lp (pairRotated_lp hf)

theorem pairMarginal_transform (hf : MemLp f 2 standardG) (z : ℂ) :
    scalarTransform (fun x => (pairMarginal f x:ℂ)) z =
      scalarTransform (fun x => (f x:ℂ)) (z/(√2:ℂ)) ^ 2 := by
  let F := fun r : ℝ × ℝ => (pairRotated f r:ℂ)*complexShift z r.1
  have hi : Integrable F (standardG.prod standardG) :=
    (pairRotated_lp hf).ofReal.integrable_mul
      ((complexShift_lp z).comp_measurePreserving measurePreserving_fst)
  have hr := planeRotate_preserving halfNoise_rotation
  have he : (∫ r, F r ∂standardG.prod standardG) =
      ∫ r, F (planeRotate halfNoise halfNoise r) ∂standardG.prod standardG := by
    have hm : AEStronglyMeasurable F ((standardG.prod standardG).map
        (planeRotate halfNoise halfNoise)) := hr.map_eq.symm ▸ hi.aestronglyMeasurable
    have hh := integral_map hr.aemeasurable hm
    rw [hr.map_eq] at hh
    exact hh
  have h1 (r) : F (planeRotate halfNoise halfNoise r) =
      ((f r.1:ℂ) * complexShift (halfNoise*z) r.1) *
      ((f r.2:ℂ) * complexShift (halfNoise*z) r.2) := by
    unfold F pairRotated
    rw [planeRotate_involution halfNoise_rotation r,complexShift_rotate halfNoise_rotation,
      Complex.ofReal_mul,mul_mul_mul_comm]
  rw [integral_prod F hi] at he
  simp_rw [h1] at he
  let G := fun x => (f x:ℂ)*complexShift (halfNoise*z) x
  rw [integral_prod_mul G G,← sq] at he
  have hh : (halfNoise:ℂ)*z = z/(√2:ℂ) := by
    rw [halfNoise,Real.sqrt_div zero_le_one,Real.sqrt_one,Complex.ofReal_div,Complex.ofReal_one]
    ring
  simp only [F,G,integral_mul_const,integral_complex_ofReal,hh] at he
  exact he

end
end V8.RealModel
