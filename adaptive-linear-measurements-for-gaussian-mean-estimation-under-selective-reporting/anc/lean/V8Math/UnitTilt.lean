import V8Math.GramGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ] {v w : κ → ℝ}

theorem unit_axis_preserving (hv : rowRead v v = 1) :
    MeasurePreserving (rowRead v) (gaussianRows κ) standardG := by
  have ho : OrthoRows (fun _ : Unit => v) := by
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact hv
  exact (gaussianCoord ()).comp (gaussianRows_preserving ho)

theorem unit_rowWeight (hv : rowRead v v = 1) (s : ℝ) (x : κ → ℝ) :
    rowWeight (s • v) x = shiftLikelihood s (rowRead v x) := by
  have h : (∑ i, (s • v) i ^ 2) = s^2 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    have he : ∑ i, v i ^ 2 = 1 := by simpa only [rowRead,← sq] using hv
    rw [he,mul_one]
  rw [rowWeight,h,rowRead_scale,shiftLikelihood]

theorem pull_unit_tilt (hv : rowRead v v = 1) (s : ℝ) :
    pullL2 (unit_axis_preserving hv) (tiltVector s) = rowTilt (s • v) := by
  apply Lp.ext
  filter_upwards [pullL2_rep (unit_axis_preserving hv) (shiftLikelihood_lp s),
    (rowWeight_lp (s • v)).coeFn_toLp] with x hx hy
  exact hx.trans ((unit_rowWeight hv s x).symm.trans hy.symm)

theorem unit_tilt_kernel (hv : rowRead v v = 1) (hw : rowRead w w = 1) (s t : ℝ) :
    inner ℝ (pullL2 (unit_axis_preserving hv) (tiltVector s))
      (pullL2 (unit_axis_preserving hw) (tiltVector t)) =
      Real.exp (s*(rowRead v w*t)) := by
  rw [pull_unit_tilt hv,pull_unit_tilt hw,rowTilt_inner,rowRead_scale,rowRead_symm v,
    rowRead_scale,rowRead_symm w,mul_comm t]

theorem unit_pair_series (hv : rowRead v v = 1) (hw : rowRead w w = 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    HasSum (fun n => rowRead v w ^ n * normalCoeff hf n * normalCoeff hg n)
      (∫ x, f (rowRead v x) * g (rowRead w x) ∂gaussianRows κ) := by
  have h := cross_normal_hasSum (unit_tilt_kernel hv hw) (hf.toLp _) (hg.toLp _)
  rw [L2.inner_def] at h
  convert h using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [pullL2_rep (unit_axis_preserving hv) hf,
    pullL2_rep (unit_axis_preserving hw) hg] with x hx hy
  simp only [RCLike.inner_apply,conj_trivial,hx,hy,mul_comm]

end
end V8.RealModel
