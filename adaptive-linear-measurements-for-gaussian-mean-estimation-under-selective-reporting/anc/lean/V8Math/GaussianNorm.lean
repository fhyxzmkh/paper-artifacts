import V8Math.HalfQuadratic
import V8Math.ScoreEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g : ℝ → ℝ}

def gNorm (f : ℝ → ℝ) := √(∫ x, f x ^ 2 ∂standardG)

theorem gNorm_nonneg (f : ℝ → ℝ) : 0 ≤ gNorm f := Real.sqrt_nonneg _

theorem gNorm_sq (f : ℝ → ℝ) : gNorm f ^ 2 = ∫ x, f x ^ 2 ∂standardG :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem gNorm_toLp (hf : MemLp f 2 standardG) : gNorm f = ‖hf.toLp f‖ := by
  rw [gNorm,realLp_square hf,Real.sqrt_sq (norm_nonneg _)]

theorem gNorm_add (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    gNorm (fun x => f x+g x) ≤ gNorm f+gNorm g := by
  change gNorm (f+g) ≤ _
  rw [gNorm_toLp (hf.add hg),MemLp.toLp_add,gNorm_toLp hf,gNorm_toLp hg]
  exact norm_add_le _ _

theorem gNorm_sub (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    gNorm (fun x => f x-g x) ≤ gNorm f+gNorm g := by
  change gNorm (f-g) ≤ _
  rw [gNorm_toLp (hf.sub hg),MemLp.toLp_sub,gNorm_toLp hf,gNorm_toLp hg]
  exact norm_sub_le _ _

theorem gNorm_mul (a : ℝ) (f : ℝ → ℝ) :
    gNorm (fun x => a*f x) = |a| * gNorm f := by
  simp only [gNorm,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem normalCoeff_sub (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) (n : ℕ) :
    normalCoeff (hf.sub hg) n = normalCoeff hf n - normalCoeff hg n := by
  unfold normalCoeff
  rw [hf.toLp_sub hg,map_sub]
  rfl

theorem normalCoeff_mul (hf : MemLp f 2 standardG) (a : ℝ) (n : ℕ) :
    normalCoeff (hf.const_mul a) n = a*normalCoeff hf n := by
  change normalCoeff (hf.const_smul a) n = _
  unfold normalCoeff
  rw [MemLp.toLp_const_smul a hf,map_smul]
  rfl

theorem normalCoeff_shift (t : ℝ) (n : ℕ) :
    normalCoeff (shiftLikelihood_lp t) n = tiltSeriesTerm t n := by
  change gaussianSeries (tiltVector t) n = _
  rw [gaussianSeries_tilt]
  rfl

end
end V8.RealModel
