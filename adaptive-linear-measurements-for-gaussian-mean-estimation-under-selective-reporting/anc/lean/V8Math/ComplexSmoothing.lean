import V8Math.CapFock
import V8Math.ComplexLinear

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℂ} {a b : ℝ}

theorem smoothC_lp (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    MemLp (smoothC a b f) 2 standardG := by
  have h := (hf.comp_measurePreserving (planeMix_preserving hab)).integrable (by norm_num)
  apply (complex_pair_lp (gaussianAverage_lp hab hf.re) (gaussianAverage_lp hab hf.im)).ae_eq
  filter_upwards [h.prod_right_ae] with z hz
  change Integrable (fun y => f (a*z+b*y)) standardG at hz
  exact Complex.ext (integral_re hz) (integral_im hz)

theorem smoothC_mean (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    (∫ z, smoothC a b f z ∂standardG) = ∫ z, f z ∂standardG := by
  have hp := planeMix_preserving hab
  have hi := (hf.comp_measurePreserving hp).integrable (by norm_num)
  have hm : AEStronglyMeasurable f ((standardG.prod standardG).map (planeMix a b)) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  have h := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at h
  exact (integral_prod _ hi).symm.trans h.symm

theorem complexShift_rotate (hab : a^2+b^2=1) (z : ℂ) (r : ℝ × ℝ) :
    complexShift z (planeRotate a b r).1 =
      complexShift (a*z) r.1 * complexShift (b*z) r.2 := by
  have h : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast hab
  simp only [complexShift,planeRotate,Complex.ofReal_add,Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  linear_combination z^2/2*h

theorem scalarTransform_smooth (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) (z : ℂ) :
    scalarTransform (smoothC a b f) z = scalarTransform f (a*z) := by
  let F := fun r : ℝ × ℝ => f (planeMix a b r)*complexShift z r.1
  have hi : Integrable F (standardG.prod standardG) :=
    (hf.comp_measurePreserving (planeMix_preserving hab)).integrable_mul
      ((complexShift_lp z).comp_measurePreserving measurePreserving_fst)
  have hr := planeRotate_preserving hab
  have he : (∫ r, F r ∂standardG.prod standardG) =
      ∫ r, F (planeRotate a b r) ∂standardG.prod standardG := by
    have hm : AEStronglyMeasurable F ((standardG.prod standardG).map (planeRotate a b)) :=
      hr.map_eq.symm ▸ hi.aestronglyMeasurable
    have hh := integral_map hr.aemeasurable hm
    rw [hr.map_eq] at hh
    exact hh
  have h1 (r) : F (planeRotate a b r) =
      (f r.1 * complexShift (a*z) r.1) * complexShift (b*z) r.2 := by
    unfold F
    rw [planeMix_rotate hab,complexShift_rotate hab,mul_assoc]
  rw [integral_prod F hi] at he
  simp_rw [h1] at he
  have h0 : (∫ u, complexShift (b*z) u ∂standardG) = 1 := by
    simpa only [scalarTransform,one_mul] using scalarTransform_one (b*z)
  rw [integral_prod_mul (fun x => f x * complexShift (a*z) x) (complexShift (b*z)),
    h0,mul_one] at he
  simp only [F,planeMix,integral_mul_const] at he
  exact he

end
end V8.RealModel
