import MeanGram
import CenteredTrace
open Unitary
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

def deviation (H : E →ₗ[ℝ] Mat) (x : E) (k : ℕ) :=
  eigAbs ((point_pos H x).isHermitian.sub (mean_pos H).isHermitian) k

def thirdBound (H : E →ₗ[ℝ] Mat) (x : E) :=
  (pointGram H x ^ 3).trace + (meanGram H ^ 3).trace -
  (meanGram H ^ 2 * pointGram H x).trace

omit [BorelSpace E] in
lemma cancel_mean {f g : E → ℝ} (hf : Integrable f γ) (hg : Integrable g γ)
    {c : ℝ} (eq : (∫ x, g x ∂γ) = c) :
    Integrable (fun x => f x + c - g x) γ ∧
      (∫ x, f x + c - g x ∂γ) = ∫ x, f x ∂γ := by
  refine ⟨(hf.add (integrable_const c)).sub hg,?_⟩
  erw [integral_sub (hf.add (integrable_const c)) hg,integral_add hf (integrable_const c),eq]
  simp

theorem third_integral (H : E →ₗ[ℝ] Mat)
    (hl : marginal (fun x => H x * (H x)ᵀ)) (hr : marginal (fun x => (H x)ᵀ*H x)) :
    Integrable (thirdBound H) γ ∧ (∀ x, deviation H x 3 ≤ thirdBound H x) ∧
    (∫ x, thirdBound H x ∂γ) ≤ 120*(Fintype.card I : ℝ) := by
  have a := cube_int H
  have b := test_int (pointGram H) (point_mom H) (meanGram H ^ 2)
  have e : (∫ x, ((meanGram H)^2 * pointGram H x).trace ∂γ) = (meanGram H ^ 3).trace := by
    rw [mean_pair,pow_succ (meanGram H) 2]
  have hh := cancel_mean a b e
  exact ⟨hh.1,fun x => center_third (point_pos H x) (mean_pos H),hh.2.trans_le (gram_six H hl hr)⟩

theorem gram_moment_bound (H : E →ₗ[ℝ] Mat)
    (hl : marginal (fun x => H x * (H x)ᵀ)) (hr : marginal (fun x => (H x)ᵀ*H x))
    {p D : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    {N : E → ℝ} (hi : Integrable N γ) (dom : ∀ x, deviation H x 1 ≤ N x)
    (bound : (∫ x, N x ∂γ) ≤ 6*p*D) :
    (gramFluct H / p)^2 ≤ 720*D := by
  obtain ⟨a,b,c⟩ := third_integral H hl hr
  rw [dim] at c
  obtain ⟨f,g⟩ := gram_integral H
  have est (t : ℝ) : 2*t*gramFluct H ≤ t^2*(6*p*D)+120*p := by
    have h := integral_mono (f.const_mul (2*t)) ((hi.const_mul (t^2)).add a) (fun x =>
      (trace_young ((point_pos H x).isHermitian.sub (mean_pos H).isHermitian) t).trans
        (add_le_add (mul_le_mul_of_nonneg_left (dom x) (sq_nonneg _)) (b x)))
    erw [integral_const_mul,g,integral_add (hi.const_mul (t^2)) a,integral_const_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) c)
  by_cases hv : gramFluct H = 0
  · have hN : 0 ≤ ∫ x, N x ∂γ := integral_nonneg fun x =>
      (sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _).trans (dom x)
    have hd := nonneg_of_mul_nonneg_right (hN.trans bound) (by positivity : 0 < 6*p)
    rw [hv,zero_div,zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have h := est (120*p/gramFluct H)
  rw [mul_assoc,div_mul_cancel₀ _ hv,div_pow,div_mul_eq_mul_div] at h
  have := (le_div_iff₀ (sq_pos_of_ne_zero hv)).mp (show 2*(120*p)-120*p ≤ (120*p)^2*(6*p*D)/(gramFluct H)^2 by linarith only [h])
  have e := (mul_le_mul_iff_right₀ (by positivity : 0 < 120*p)).mp (show (120*p)*(gramFluct H)^2 ≤ (120*p)*(720*D*p^2) by linarith only [this])
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact e

end
end Polar

#print axioms Polar.cancel_mean
#print axioms Polar.third_integral
#print axioms Polar.gram_moment_bound
