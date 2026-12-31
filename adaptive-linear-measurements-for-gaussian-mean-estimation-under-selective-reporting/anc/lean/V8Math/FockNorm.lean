import V8Math.FockEvaluation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι]

theorem complexLp_energy {X : Type} [MeasurableSpace X] {P : Measure X} (f : Lp ℂ 2 P) :
    (∫ x, ‖f x‖^2 ∂P) = ‖f‖^2 := by
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
  rw [← L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq] using h

theorem fockEvaluation_lp (f : ComplexL2 ι) :
    MemLp (fockEvaluation f) 2 (complexRows ι) :=
  (Lp.memLp (fockIsometry ι f)).ae_eq (fockEvaluation_ae f)

theorem fockEvaluation_norm (f : ComplexL2 ι) :
    (∫ z, ‖fockEvaluation f z‖^2 ∂complexRows ι) = ‖f‖^2 := by
  rw [← (fockIsometry ι).norm_map f,← complexLp_energy]
  apply integral_congr_ae
  filter_upwards [fockEvaluation_ae f] with z hz
  rw [hz]

theorem fockEvaluation_function {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 (gaussianRows ι))
    (z : ι → ℂ) :
    fockEvaluation (hf.toLp f) z = ∫ y, f y*shiftProduct z y ∂gaussianRows ι := by
  rw [fockEvaluation_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

/-- The product Gaussian transform is isometric, as an equality of
    ordinary integrals with square integrability on the transform side. -/
theorem complex_transform_isometry {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 (gaussianRows ι)) :
    MemLp (fun z => ∫ y, f y*shiftProduct z y ∂gaussianRows ι) 2 (complexRows ι) ∧
      (∫ z, ‖∫ y, f y*shiftProduct z y ∂gaussianRows ι‖^2 ∂complexRows ι) =
        ∫ y, ‖f y‖^2 ∂gaussianRows ι := by
  simp_rw [← fockEvaluation_function hf]
  refine ⟨fockEvaluation_lp _,?_⟩
  rw [fockEvaluation_norm,← complexLp_energy]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

end
end V8.RealModel
