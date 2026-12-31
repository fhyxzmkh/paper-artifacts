import V8Math.NormalScore
import Mathlib.Probability.Moments.MGFAnalytic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N : ℕ} {d : (Fin N → ℝ) → ℝ}

def normalExpect (d : (Fin N → ℝ) → ℝ) (θ : ℝ) := ∫ x, d x ∂normalSample N θ
def allSum (N : ℕ) := rowRead (fun _ : Fin N => 1)

theorem normalExpect_formula (md : Measurable d) (hd : ∀ x, 0 ≤ d x) :
    normalExpect d = fun θ => mgf (allSum N) (weightedRows d) θ * exp (-(N*θ^2/2)) := by
  funext θ
  rw [normalExpect,normalSample_expect,allSum,weightedRows_mgf md hd]

theorem normalExpect_domain (md : Measurable d) (hd : ∀ x, 0 ≤ d x)
    (bd : UniformBound d) (θ : ℝ) : θ ∈ interior (integrableExpSet (allSum N) (weightedRows d)) := by
  obtain ⟨B,_,hB⟩ := bd
  have hf : MemLp d 2 (gaussianRows (Fin N)) := MemLp.of_bound md.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have he : integrableExpSet (allSum N) (weightedRows d) = univ :=
    Set.eq_univ_of_forall fun t => weightedRows_exp md hf hd (fun _ => 1) t
  rw [he,interior_univ]
  trivial

theorem normalExpect_analytic_nn (md : Measurable d) (hd : ∀ x, 0 ≤ d x)
    (bd : UniformBound d) (θ : ℝ) : AnalyticAt ℝ (normalExpect d) θ := by
  have ha : AnalyticAt ℝ (fun t : ℝ => -(N*t^2/2)) θ := by fun_prop
  rw [normalExpect_formula md hd]
  exact (analyticAt_mgf (normalExpect_domain md hd bd θ)).mul ha.rexp

theorem normalTilt_derivative (md : Measurable d) (hd : ∀ x, 0 ≤ d x)
    (bd : UniformBound d) (θ : ℝ) :
    HasDerivAt (mgf (allSum N) (weightedRows d))
      (∫ x, d x*allSum N x*exp (θ*allSum N x) ∂gaussianRows (Fin N)) θ := by
  have h := hasDerivAt_mgf (normalExpect_domain md hd bd θ)
  rw [weightedRows,integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simp only [fun x => ENNReal.toReal_ofReal (hd x),smul_eq_mul,← mul_assoc] at h
  exact h

theorem normalTilt_scale (N : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-(N*t^2/2))) (exp (-(N*θ^2/2))*(-(N*θ))) θ := by
  convert (((((hasDerivAt_id' θ).pow 2).const_mul (N:ℝ)).div_const 2).neg).exp using 1
  norm_num
  ring

end
end V8.RealModel
