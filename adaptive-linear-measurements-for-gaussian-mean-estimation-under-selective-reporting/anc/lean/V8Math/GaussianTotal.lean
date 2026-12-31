import V8Math.RowLaplace

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι]

theorem gaussianRows_separates_real {f : (ι → ℝ) → ℝ} (mf : Measurable f)
    (hf : MemLp f 2 (gaussianRows ι))
    (h : ∀ w : ι → ℝ, (∫ y, f y * Real.exp (rowRead w y) ∂gaussianRows ι) = 0) :
    f =ᵐ[gaussianRows ι] 0 := by
  let p := fun y => |f y| + f y
  let q := fun y => |f y|
  have mp : Measurable p := (continuous_abs.measurable.comp mf).add mf
  have mq : Measurable q := continuous_abs.measurable.comp mf
  have hp : MemLp p 2 (gaussianRows ι) := hf.abs.add hf
  have hq : MemLp q 2 (gaussianRows ι) := hf.abs
  have p0 (y) : 0 ≤ p y := by unfold p; linarith [neg_le_abs (f y)]
  have q0 (y) : 0 ≤ q y := abs_nonneg _
  let _ := weightedRows_finite hp p0
  let _ := weightedRows_finite hq q0
  have he (w : ι → ℝ) : mgf (rowRead w) (weightedRows p) = mgf (rowRead w) (weightedRows q) := by
    funext t
    rw [weightedRows_mgf mp p0,weightedRows_mgf mq q0]
    have hx := rowExp_lp w t
    have i₁ : Integrable (fun y => q y * Real.exp (t*rowRead w y)) (gaussianRows ι) :=
      hq.integrable_mul hx
    have i₂ : Integrable (fun y => f y * Real.exp (t*rowRead w y)) (gaussianRows ι) :=
      hf.integrable_mul hx
    have hh := h (t • w)
    simp_rw [rowRead_scale] at hh
    have e (y) : p y * Real.exp (t * rowRead w y) =
        q y * Real.exp (t * rowRead w y) + f y * Real.exp (t * rowRead w y) :=
      add_mul _ _ _
    simp_rw [e]
    rw [integral_add i₁ i₂,hh,add_zero]
  have heq := row_laplace_unique (weightedRows_exp mp hp p0) he
  have ha := (withDensity_eq_iff_of_sigmaFinite (μ := gaussianRows ι)
    mp.ennreal_ofReal.aemeasurable mq.ennreal_ofReal.aemeasurable).mp heq
  filter_upwards [ha] with y hy
  have hv := congrArg ENNReal.toReal hy
  have he' : p y = q y := by
    simpa only [ENNReal.toReal_ofReal (p0 y),ENNReal.toReal_ofReal (q0 y)] using hv
  unfold p q at he'
  exact add_left_cancel (he'.trans (add_zero _).symm)

theorem rowExp_one_lp (w : ι → ℝ) :
    MemLp (fun y => Real.exp (rowRead w y)) 2 (gaussianRows ι) := by
  simpa only [one_mul] using rowExp_lp w 1

def expVector (w : ι → ℝ) : Lp ℝ 2 (gaussianRows ι) :=
  (rowExp_one_lp w).toLp _

theorem inner_expVector (w : ι → ℝ) (f : Lp ℝ 2 (gaussianRows ι)) :
    inner ℝ (expVector w) f = ∫ y, f y * Real.exp (rowRead w y) ∂gaussianRows ι := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(rowExp_one_lp w).coeFn_toLp] with y hy
  simp only [expVector,RCLike.inner_apply,conj_trivial,hy]

/-- Totality of real exponential vectors on an arbitrary finite Gaussian
    product, including the zero-dimensional case. -/
theorem gaussian_exp_span (ι : Type) [Fintype ι] :
    (Submodule.span ℝ (Set.range (expVector (ι := ι)))).topologicalClosure = ⊤ := by
  let V := Submodule.span ℝ (Set.range (expVector (ι := ι)))
  have hv : V.orthogonal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h (w : ι → ℝ) : (∫ y, f y * Real.exp (rowRead w y) ∂gaussianRows ι) = 0 := by
      rw [← inner_expVector]
      exact (V.mem_orthogonal f).mp hf _ (Submodule.subset_span (Set.mem_range_self w))
    apply Lp.ext
    exact (gaussianRows_separates_real (Lp.stronglyMeasurable f).measurable (Lp.memLp f) h).trans
      (Lp.coeFn_zero _ _ _).symm
  change V.topologicalClosure = ⊤
  rw [← V.orthogonal_orthogonal_eq_closure,hv,Submodule.bot_orthogonal_eq_top]

end
end V8.RealModel
