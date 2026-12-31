import V8Math.KernelIsometry
import V8Math.TiltSpan
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev RealSeries := lp (fun _ : ℕ => ℝ) 2

def tiltSeriesTerm (t : ℝ) (n : ℕ) := t^n / √(n.factorial:ℝ)

theorem tiltSeries_mul (s t : ℝ) (n : ℕ) :
    tiltSeriesTerm s n * tiltSeriesTerm t n = (s*t)^n/n.factorial := by
  rw [tiltSeriesTerm,tiltSeriesTerm,div_mul_div_comm,Real.mul_self_sqrt (by positivity),mul_pow]

theorem exp_series_sum (t : ℝ) :
    HasSum (fun j : ℕ => t^j / j.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem tiltSeries_mem (t : ℝ) : Memℓp (tiltSeriesTerm t) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
  have e (n : ℕ) : ‖tiltSeriesTerm t n‖ ^ (2:ENNReal).toReal =
      (t*t)^n / n.factorial := by
    rw [← tiltSeries_mul]
    norm_num [Real.norm_eq_abs,sq_abs,← sq]
  simp_rw [e]
  exact (exp_series_sum _).summable

def tiltSeries (t : ℝ) : RealSeries := ⟨tiltSeriesTerm t,tiltSeries_mem t⟩

theorem inner_tiltSeries (s t : ℝ) :
    inner ℝ (tiltSeries s) (tiltSeries t) = Real.exp (s*t) := by
  rw [lp.inner_eq_tsum,← (exp_series_sum _).tsum_eq]
  apply tsum_congr
  intro n
  rw [RCLike.inner_apply,conj_trivial,mul_comm]
  exact tiltSeries_mul _ _ _

/-- Construct a coefficient isometry by matching the exact Gram kernels.
    We only need an embedding into the sequence space. -/
theorem gaussianSeries_exists :
    ∃ U : Lp ℝ 2 standardG →ₗᵢ[ℝ] RealSeries, ∀ t, U (tiltVector t) = tiltSeries t :=
  kernel_isometry tiltVector tiltSeries tiltVector_span
    (fun s t => (inner_tiltVector s t).trans (inner_tiltSeries s t).symm)

def gaussianSeries : Lp ℝ 2 standardG →ₗᵢ[ℝ] RealSeries :=
  Classical.choose gaussianSeries_exists

theorem gaussianSeries_tilt (t : ℝ) : gaussianSeries (tiltVector t) = tiltSeries t :=
  Classical.choose_spec gaussianSeries_exists t

theorem gaussianSeries_energy (f : Lp ℝ 2 standardG) :
    HasSum (fun n => (gaussianSeries f n)^2) (‖f‖^2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (gaussianSeries f) (gaussianSeries f)
  rw [LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq] at h
  simpa only [RCLike.inner_apply,conj_trivial,sq] using h

theorem gaussianSeries_transform (f : Lp ℝ 2 standardG) (t : ℝ) :
    HasSum (fun n => gaussianSeries f n * tiltSeriesTerm t n)
      (∫ x, f x * shiftLikelihood t x ∂standardG) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (gaussianSeries (tiltVector t)) (gaussianSeries f)
  rw [LinearIsometry.inner_map_map,gaussianSeries_tilt] at h
  have he : inner ℝ (tiltVector t) f = ∫ x, f x * shiftLikelihood t x ∂standardG := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(shiftLikelihood_lp t).coeFn_toLp] with x hx
    simp only [tiltVector,RCLike.inner_apply,conj_trivial,hx]
  rw [he] at h
  simp only [RCLike.inner_apply,conj_trivial] at h
  exact h

end
end V8.RealModel
