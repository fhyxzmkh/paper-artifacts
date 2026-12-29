import GaussianMoments
import TracePairs
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace
omit [Fintype I] [DecidableEq I] in
theorem gaussian_two (s : ℝ) (hs : s^2=1) :
    (Γ).map (fun z : E × E => z.1 + s • z.2) =
      (γ).map (fun x : E => √2 • x) := by
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = charFun (γ) t * charFun (γ) (s • t) := by
      rw [charFun_apply,charFun_apply,charFun_apply,
        integral_map (by fun_prop) (by fun_prop),← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,
        Complex.ofReal_add,Complex.exp_add,add_mul]
    _ = charFun (γ) (√2 • t) := by
      simp only [charFun_stdGaussian,norm_smul,Real.norm_eq_abs]
      rw [← Complex.exp_add]
      congr 1
      have a : ((|s| : ℝ) : ℂ)^2 = 1 := by exact_mod_cast (sq_abs s).trans hs
      have b : ((|√2| : ℝ) : ℂ)^2 = 2 := by exact_mod_cast (sq_abs _).trans (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
      simp only [Complex.ofReal_mul,mul_pow,a,b]
      ring
    _ = _ := by
      rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
      simp only [real_inner_smul_right,real_inner_smul_left]

def powerMean (H : E →ₗ[ℝ] Mat) (k : ℕ) := ∫ x, (H x ^ k).trace ∂γ

lemma sum_power (H : E →ₗ[ℝ] Mat) (s : ℝ) (hs : s^2=1) (k : ℕ) :
    Integrable (fun z : E × E => ((H z.1 + s • H z.2)^k).trace) Γ ∧
    (∫ z : E × E, ((H z.1 + s • H z.2)^k).trace ∂Γ) = (√2)^k * powerMean H k := by
  let f (x : E) := (H x ^ k).trace
  have hc : Continuous H := H.toContinuousLinearMap.continuous
  have mf : Measurable f := by unfold f; fun_prop
  have eq : (fun z : E × E => ((H z.1 + s • H z.2)^k).trace) =
      f ∘ (fun z => z.1 + s • z.2) := by ext z; simp [f]
  have sc : f ∘ (fun x : E => √2 • x) = fun x => (√2)^k * f x := by
    ext x; simp [f,smul_pow]
  rw [eq,← integrable_map_measure mf.aestronglyMeasurable (by fun_prop),
    Function.comp_def,← integral_map (by fun_prop) mf.aestronglyMeasurable,
    gaussian_two s hs,integrable_map_measure mf.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) mf.aestronglyMeasurable,sc]
  exact ⟨(trace_int H k).const_mul _,by simp [f,smul_pow,integral_const_mul,powerMean]⟩

end
end Polar

#print axioms Polar.gaussian_two
#print axioms Polar.sum_power
