import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal

namespace Paper

noncomputable def hermiteEval (j : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite j)

theorem continuous_hermiteEval (j : ℕ) : Continuous (hermiteEval j) :=
  (Polynomial.hermite j).continuous_aeval

theorem polynomialEval_integrable_gaussian (p : ℝ[X]) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x => p.eval x) (gaussianReal m v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact hp.add hq
  | monomial k a =>
      have hk := (memLp_id_gaussianReal (μ := m) (v := v) (k : ℝ≥0)).integrable_norm_pow'
      have hpow : Integrable (fun x : ℝ => x ^ k) (gaussianReal m v) :=
        hk.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by simp [norm_pow])
      simpa only [Polynomial.eval_monomial] using hpow.const_mul a

theorem hermiteEval_integrable_gaussian (j : ℕ) (m : ℝ) (v : ℝ≥0) :
    Integrable (hermiteEval j) (gaussianReal m v) := by
  change Integrable (fun x => Polynomial.aeval x (Polynomial.hermite j)) (gaussianReal m v)
  simpa only [Polynomial.aeval_def, Polynomial.eval_map] using
    polynomialEval_integrable_gaussian ((Polynomial.hermite j).map (algebraMap ℤ ℝ)) m v

theorem hermiteEval_memLp_gaussian (j : ℕ) (m : ℝ) (v : ℝ≥0) :
    MemLp (hermiteEval j) 2 (gaussianReal m v) := by
  refine (memLp_two_iff_integrable_sq (continuous_hermiteEval j).aestronglyMeasurable).2 ?_
  let p := ((Polynomial.hermite j).map (algebraMap ℤ ℝ)) ^ 2
  have hp (x : ℝ) : p.eval x = (hermiteEval j x)^2 := by
    dsimp only [p]
    rw [Polynomial.eval_pow, Polynomial.eval_map]
    rfl
  exact (polynomialEval_integrable_gaussian p m v).congr (ae_of_all _ hp)

private theorem hasDerivAt_hermiteGenerating (x c t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (x * (c * u) - (c * u)^2 / 2))
      (c * (x - c * t) * Real.exp (x * (c * t) - (c * t)^2 / 2)) t := by
  have h : HasDerivAt (fun u : ℝ => c*u) c t := by
    simpa only [id, mul_one] using (hasDerivAt_id t).const_mul c
  have hArg : HasDerivAt (fun u : ℝ => x * (c * u) - (c * u)^2 / 2) (c * (x - c*t)) t := by
    convert (h.const_mul x).sub ((h.pow 2).div_const 2) using 1
    ring
  simpa only [mul_comm] using hArg.exp

private theorem iteratedDeriv_hermiteGenerating (j : ℕ) (x c : ℝ) :
    iteratedDeriv j (fun t : ℝ => Real.exp (x * (c * t) - (c * t)^2 / 2)) =
      fun t => c^j * hermiteEval j (x - c * t) * Real.exp (x * (c * t) - (c * t)^2 / 2) := by
  induction j with
  | zero => simp [hermiteEval, Polynomial.hermite_zero]
  | succ j hj =>
      rw [iteratedDeriv_succ, hj]
      funext t
      have hComp := ((Polynomial.hermite j).hasDerivAt_aeval (x - c * t)).comp t
        (((hasDerivAt_id t).const_mul c).const_sub x)
      have h : HasDerivAt
          (fun u => c^j * hermiteEval j (x - c*u) * Real.exp (x * (c*u) - (c*u)^2 / 2)) _ t :=
        (hComp.const_mul (c ^ j)).mul (hasDerivAt_hermiteGenerating x c t)
      rw [h.deriv]
      simp only [hermiteEval, Function.comp_apply, id, Polynomial.hermite_succ, map_sub,
        map_mul, Polynomial.aeval_X]
      ring

private theorem iteratedDeriv_expLinear (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (t * x)) =
      fun t => x^n * Real.exp (t * x) := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [iteratedDeriv_succ, hn]
      funext t
      have h : HasDerivAt (fun u : ℝ => x^n * Real.exp (u*x)) _ t :=
        ((hasDerivAt_id t).mul_const x).exp.const_mul (x ^ n)
      rw [h.deriv]
      simp only [id]
      ring

private theorem hermiteEval_eq_derivativeSum (n : ℕ) (x : ℝ) :
    hermiteEval n x = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * x^j * iteratedDeriv (n - j) (fun t : ℝ => Real.exp (-(t^2 / 2))) 0 := by
  have hfun : (fun t : ℝ => Real.exp (t*x) * Real.exp (-(t^2 / 2))) =
      fun t => Real.exp (x * (1 * t) - (1 * t)^2 / 2) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  have h := iteratedDeriv_fun_mul
    (n := n) (x := (0 : ℝ)) (f := fun t => Real.exp (t*x))
    (g := fun t => Real.exp (-(t^2 / 2))) (by fun_prop) (by fun_prop)
  rw [hfun, iteratedDeriv_hermiteGenerating] at h
  simpa [iteratedDeriv_expLinear] using h

private theorem integral_hermiteEval_eq_centeredMGF (n : ℕ) (m : ℝ) (v : ℝ≥0) :
    (∫ x, hermiteEval n x ∂gaussianReal m v) =
      iteratedDeriv n (fun t : ℝ => Real.exp (m*t + ((v : ℝ) - 1)*t^2/2)) 0 := by
  let a := fun t : ℝ => Real.exp (m*t + (v : ℝ)*t^2/2)
  let b := fun t : ℝ => Real.exp (-(t^2/2))
  have ha : a = mgf id (gaussianReal m v) := by
    rw [mgf_id_gaussianReal]
  have ha' : 0 ∈ interior (integrableExpSet id (gaussianReal m v)) := by
    simp [integrableExpSet_id_gaussianReal]
  have hprod : (fun t => a t * b t) = fun t : ℝ => Real.exp (m*t + ((v : ℝ) - 1)*t^2/2) := by
    funext t
    dsimp [a, b]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hprod, iteratedDeriv_fun_mul (f := a) (g := b)
    (by dsimp [a]; fun_prop) (by dsimp [b]; fun_prop)]
  simp_rw [hermiteEval_eq_derivativeSum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ha, iteratedDeriv_mgf_zero ha']
    rw [integral_mul_const, integral_const_mul]
    rfl
  · intro i _
    have hi : Integrable (fun x : ℝ => x ^ i) (gaussianReal m v) := by
      simpa using polynomialEval_integrable_gaussian ((X : ℝ[X])^i) m v
    exact (hi.const_mul (n.choose i : ℝ)).mul_const _

theorem integral_hermiteEval_gaussian_shift (n : ℕ) (m : ℝ) :
    (∫ x, hermiteEval n x ∂gaussianReal m 1) = m ^ n := by
  rw [integral_hermiteEval_eq_centeredMGF]
  have h : (fun t : ℝ => Real.exp (m*t + (((1 : ℝ≥0) : ℝ) - 1)*t^2/2)) =
      fun t => Real.exp (t*m) := by
    funext t
    congr 1
    simp [mul_comm]
  rw [h, iteratedDeriv_expLinear]
  simp

theorem integral_hermiteEval_gaussian_scaled (n : ℕ) (x c : ℝ) (v : ℝ≥0)
    (hVar : (v : ℝ) = 1 - c ^ 2) :
    (∫ y, hermiteEval n y ∂gaussianReal (c*x) v) = c ^ n * hermiteEval n x := by
  rw [integral_hermiteEval_eq_centeredMGF]
  have h : (fun t : ℝ => Real.exp (c*x*t + ((v : ℝ) - 1)*t^2/2)) =
      fun t => Real.exp (x * (c*t) - (c*t)^2 / 2) := by
    funext t
    congr 1
    rw [hVar]
    ring
  rw [h, iteratedDeriv_hermiteGenerating]
  simp

theorem integral_hermiteEval_gaussian_smoothing (n : ℕ) (x c : ℝ)
    (hVar : 0 ≤ 1 - c ^ 2) :
    (∫ y, hermiteEval n (c*x + Real.sqrt (1 - c^2) * y) ∂gaussianReal 0 1) =
      c ^ n * hermiteEval n x := by
  let b := Real.sqrt (1 - c^2)
  let v : ℝ≥0 := ⟨1 - c^2, hVar⟩
  have hb : b ^ 2 = (v : ℝ) := Real.sq_sqrt hVar
  have hMap : (gaussianReal 0 1).map (fun y => c*x + b*y) = gaussianReal (c*x) v := by
    rw [show (fun y => c*x + b*y) = (fun z => c*x + z) ∘ (fun y => b*y) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    have hv : NNReal.mk (b^2) (sq_nonneg b) = v := by
      apply NNReal.eq
      exact hb
    rw [mul_one, mul_zero, zero_add, hv]
  have hMeas : Measurable (fun y : ℝ => c*x + b*y) := by fun_prop
  calc
    _ = ∫ y, hermiteEval n y ∂((gaussianReal 0 1).map (fun z => c*x + b*z)) :=
      (integral_map hMeas.aemeasurable (continuous_hermiteEval n).aestronglyMeasurable).symm
    _ = ∫ y, hermiteEval n y ∂gaussianReal (c*x) v := by rw [hMap]
    _ = _ := integral_hermiteEval_gaussian_scaled n x c v rfl

end Paper
