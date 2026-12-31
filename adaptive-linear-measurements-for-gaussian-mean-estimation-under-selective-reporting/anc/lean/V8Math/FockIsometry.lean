import V8Math.FockKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

theorem rowWeight_separates {f : (ι → ℝ) → ℝ} (mf : Measurable f) (hf : MemLp f 2 (gaussianRows ι))
    (h : ∀ t, (∫ y, f y*rowWeight t y ∂gaussianRows ι) = 0) : f =ᵐ[gaussianRows ι] 0 := by
  apply gaussianRows_separates_real mf hf
  intro w
  have h' := h w
  simp only [rowWeight,Real.exp_sub,← mul_div_assoc,integral_div] at h'
  exact (div_eq_zero_iff.mp h').resolve_right (Real.exp_pos _).ne'

theorem complexRowTilt_separates {f : ComplexL2 ι}
    (h : ∀ t, inner ℂ (complexRowTilt t) f = 0) : f = 0 := by
  have he (t : ι → ℝ) : (∫ y, f y * (rowWeight t y:ℂ) ∂gaussianRows ι) = 0 := by
    have ht := h t
    rw [L2.inner_def] at ht
    refine Eq.trans (integral_congr_ae ?_) ht
    filter_upwards [complexRowTilt_ae t] with y hy
    simp only [RCLike.inner_apply,hy,Complex.conj_ofReal]
  have hi (t : ι → ℝ) : Integrable (fun y => f y * (rowWeight t y:ℂ)) (gaussianRows ι) :=
    (Lp.memLp f).integrable_mul ((rowWeight_lp t).ofReal (K := ℂ))
  have hr : (fun y => (f y).re) =ᵐ[gaussianRows ι] 0 := by
    apply rowWeight_separates (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable f).measurable)
      (Lp.memLp f).re
    intro t
    have hv := integral_re (hi t)
    rw [he] at hv
    simpa using hv
  have him : (fun y => (f y).im) =ᵐ[gaussianRows ι] 0 := by
    apply rowWeight_separates (Complex.continuous_im.measurable.comp (Lp.stronglyMeasurable f).measurable)
      (Lp.memLp f).im
    intro t
    have hv := integral_im (hi t)
    rw [he] at hv
    simpa using hv
  apply Lp.ext
  filter_upwards [hr,him,Lp.coeFn_zero ℂ 2 (gaussianRows ι)] with y hy hz hw
  rw [hw]
  exact Complex.ext hy hz

theorem complexRowTilt_span (ι : Type) [Fintype ι] :
    (Submodule.span ℂ (Set.range (complexRowTilt (ι := ι)))).topologicalClosure = ⊤ := by
  let V := Submodule.span ℂ (Set.range (complexRowTilt (ι := ι)))
  have hv : V.orthogonal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply complexRowTilt_separates
    intro t
    exact (V.mem_orthogonal f).mp hf _ (Submodule.subset_span (Set.mem_range_self t))
  change V.topologicalClosure = ⊤
  rw [← V.orthogonal_orthogonal_eq_closure,hv,Submodule.bot_orthogonal_eq_top]

theorem fockIsometry_exists (ι : Type) [Fintype ι] :
    ∃ U : ComplexL2 ι →ₗᵢ[ℂ] FockL2 ι, ∀ t, U (complexRowTilt t) = fockExponential t :=
  kernel_isometry complexRowTilt fockExponential (complexRowTilt_span ι) fock_kernel

def fockIsometry (ι : Type) [Fintype ι] : ComplexL2 ι →ₗᵢ[ℂ] FockL2 ι :=
  Classical.choose (fockIsometry_exists ι)

theorem fockIsometry_tilt (t : ι → ℝ) :
    fockIsometry ι (complexRowTilt t) = fockExponential t :=
  Classical.choose_spec (fockIsometry_exists ι) t

end
end V8.RealModel
