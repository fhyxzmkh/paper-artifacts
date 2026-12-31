import V8Math.GaussianTotal
import V8Math.SignalDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem shiftLikelihood_lp (t : ℝ) : MemLp (shiftLikelihood t) 2 standardG := by
  apply (memLp_two_iff_integrable_sq (shiftLikelihood_meas t).aestronglyMeasurable).mpr
  have e (x : ℝ) : shiftLikelihood t x ^ 2 = Real.exp (-t^2)*Real.exp ((2*t)*x) := by
    rw [shiftLikelihood,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [e]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

def tiltVector (t : ℝ) : Lp ℝ 2 standardG := (shiftLikelihood_lp t).toLp _

theorem inner_tiltVector (s t : ℝ) : inner ℝ (tiltVector s) (tiltVector t) =
    Real.exp (s*t) := by
  rw [L2.inner_def]
  have e : (fun y => inner ℝ (tiltVector s y) (tiltVector t y)) =ᵐ[standardG]
      fun y => Real.exp (s*t) * shiftLikelihood (s+t) y := by
    filter_upwards [(shiftLikelihood_lp s).coeFn_toLp,(shiftLikelihood_lp t).coeFn_toLp]
      with y hs ht
    simp only [tiltVector,RCLike.inner_apply,conj_trivial,hs,ht,shiftLikelihood,← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae e,integral_const_mul,show (∫ y, shiftLikelihood (s+t) y ∂standardG) =
    1 from (standardG_tilt _).2,mul_one]

theorem gaussian_tilts_separate {f : ℝ → ℝ} (hm : Measurable f) (hf : MemLp f 2 standardG)
    (h : ∀ t : ℝ, (∫ y, f y * shiftLikelihood t y ∂standardG) = 0) :
    f =ᵐ[standardG] 0 := by
  let ev := fun y : Unit → ℝ => y ()
  have he : MeasurePreserving ev (gaussianRows Unit) standardG :=
    measurePreserving_eval (fun _ : Unit => standardG) ()
  have hv : (f ∘ ev) =ᵐ[gaussianRows Unit] 0 := by
    apply gaussianRows_separates_real (hm.comp he.measurable) (hf.comp_measurePreserving he)
    intro w
    have e (y : Unit → ℝ) : f (ev y) * Real.exp (rowRead w y) =
        Real.exp ((w ())^2/2)*(f (ev y)*shiftLikelihood (w ()) (ev y)) := by
      have hr : rowRead w y = w ()*ev y := by simp [rowRead,ev]
      rw [hr,shiftLikelihood,mul_left_comm (Real.exp _),← Real.exp_add]
      congr 2
      ring
    simp only [Function.comp_apply,e]
    rw [integral_const_mul]
    have hx := integral_map he.aemeasurable
      (hm.mul (shiftLikelihood_meas (w ()))).aestronglyMeasurable
    rw [he.map_eq] at hx
    change (∫ y, f y * shiftLikelihood (w ()) y ∂standardG) =
      ∫ y, f (ev y)*shiftLikelihood (w ()) (ev y) ∂gaussianRows Unit at hx
    rw [← hx,h,mul_zero]
  rw [← he.map_eq]
  exact (ae_map_iff he.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr hv

theorem tiltVector_span :
    (Submodule.span ℝ (Set.range tiltVector)).topologicalClosure = ⊤ := by
  let V := Submodule.span ℝ (Set.range tiltVector)
  have hv : V.orthogonal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h (t : ℝ) : (∫ y, f y * shiftLikelihood t y ∂standardG) = 0 := by
      have hh := (V.mem_orthogonal f).mp hf (tiltVector t)
        (Submodule.subset_span (Set.mem_range_self t))
      rw [L2.inner_def] at hh
      refine Eq.trans (integral_congr_ae ?_) hh
      filter_upwards [(shiftLikelihood_lp t).coeFn_toLp] with y hy
      simp only [tiltVector,RCLike.inner_apply,conj_trivial,hy]
    apply Lp.ext
    exact (gaussian_tilts_separate (Lp.stronglyMeasurable f).measurable (Lp.memLp f) h).trans
      (Lp.coeFn_zero _ _ _).symm
  change V.topologicalClosure = ⊤
  rw [← V.orthogonal_orthogonal_eq_closure,hv,Submodule.bot_orthogonal_eq_top]

end
end V8.RealModel
