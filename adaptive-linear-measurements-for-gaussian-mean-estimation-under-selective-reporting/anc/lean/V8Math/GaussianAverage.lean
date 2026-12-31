import V8Math.PlaneRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Gaussian smoothing with an explicit complementary coefficient. -/
def gaussianAverage (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  ∫ y, f (a*z+b*y) ∂standardG

variable {f : ℝ → ℝ} {a b : ℝ}

theorem gaussianAverage_lp (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    MemLp (gaussianAverage a b f) 2 standardG :=
  marginalL_lp (hf.comp_measurePreserving (planeMix_preserving hab))

theorem gaussianAverage_transform (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) (t : ℝ) :
    (∫ z, gaussianAverage a b f z * shiftLikelihood t z ∂standardG) =
      ∫ z, f z * shiftLikelihood (a*t) z ∂standardG := by
  let F := fun r : ℝ × ℝ => f (planeMix a b r)*shiftLikelihood t r.1
  have hi : Integrable F (standardG.prod standardG) :=
    (hf.comp_measurePreserving (planeMix_preserving hab)).integrable_mul
      ((shiftLikelihood_lp t).comp_measurePreserving measurePreserving_fst)
  have hr := planeRotate_preserving hab
  have he : (∫ r, F r ∂standardG.prod standardG) =
      ∫ r, F (planeRotate a b r) ∂standardG.prod standardG := by
    have hm : AEStronglyMeasurable F ((standardG.prod standardG).map (planeRotate a b)) :=
      hr.map_eq.symm ▸ hi.aestronglyMeasurable
    have hh := integral_map hr.aemeasurable hm
    rw [hr.map_eq] at hh
    exact hh
  have h1 (r) : F (planeRotate a b r) =
      (f r.1 * shiftLikelihood (a*t) r.1) * shiftLikelihood (b*t) r.2 := by
    rw [show F (planeRotate a b r) = f (planeMix a b (planeRotate a b r)) *
      shiftLikelihood t (planeRotate a b r).1 by rfl,planeMix_rotate hab,
      shiftLikelihood_rotate hab,mul_assoc]
  rw [integral_prod F hi] at he
  simp_rw [h1] at he
  rw [integral_prod_mul (fun z => f z * shiftLikelihood (a*t) z) (shiftLikelihood (b*t)),
    show (∫ y, shiftLikelihood (b*t) y ∂standardG) = 1 from (standardG_tilt _).2,mul_one] at he
  simp only [F,planeMix,integral_mul_const] at he
  exact he

theorem gaussianAverage_coeff (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    normalCoeff (gaussianAverage_lp hab hf) = fun n => a^n * normalCoeff hf n := by
  apply tiltSeries_unique (normalCoeff_transform (gaussianAverage_lp hab hf))
  intro t
  rw [gaussianAverage_transform hab hf]
  apply (normalCoeff_transform hf (a*t)).congr_fun
  intro n
  rw [tiltSeriesTerm,tiltSeriesTerm,mul_pow]
  ring

theorem gaussianAverage_parseval (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    HasSum (fun n => (a^2)^n * normalCoeff hf n ^ 2)
      (∫ z, gaussianAverage a b f z ^2 ∂standardG) := by
  apply (normalCoeff_parseval (gaussianAverage_lp hab hf)).congr_fun
  intro n
  rw [gaussianAverage_coeff hab hf,mul_pow]
  ring

end
end V8.RealModel
