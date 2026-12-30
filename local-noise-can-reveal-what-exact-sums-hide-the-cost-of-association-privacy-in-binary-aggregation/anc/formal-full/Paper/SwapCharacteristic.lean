import Paper.Characteristic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set Filter
open Complex (I)

variable {A : Type*} [Fintype A]

noncomputable def projectionCharacteristic (p z : A → ℝ) (s : ℝ) : ℂ :=
  complexExpectation p (fun a => phase (s*z a))

private noncomputable def projectionCharacteristicDerivative (p z : A → ℝ) (k : ℕ)
    (s : ℝ) : ℂ :=
  complexExpectation p (fun a => ((z a : ℂ)*I)^k * phase (s*z a))

private theorem phase_scale_hasDerivAt (w s : ℝ) :
    HasDerivAt (fun u : ℝ => phase (u*w)) (((w : ℂ)*I) * phase (s*w)) s := by
  let c := (w : ℂ)*I
  have hd : HasDerivAt (fun u : ℂ => Complex.exp (u*c)) (Complex.exp ((s : ℂ)*c) * c) s := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (s : ℂ)).mul_const c).cexp
  have he := hd.comp_ofReal
  convert he using 1
  · funext u
    simp only [phase, Complex.ofReal_mul, c]
    ring_nf
  · unfold phase c
    push_cast
    ring_nf

private theorem projectionCharacteristicDerivative_hasDerivAt (p z : A → ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (projectionCharacteristicDerivative p z k)
      (projectionCharacteristicDerivative p z (k+1) s) s := by
  unfold projectionCharacteristicDerivative complexExpectation
  have h (a : A) : HasDerivAt (fun s : ℝ => (p a : ℂ)*((z a : ℂ)*I)^k*phase (s*z a))
      ((p a : ℂ)*((z a : ℂ)*I)^(k+1)*phase (s*z a)) s := by
    convert (phase_scale_hasDerivAt (z a) s).const_mul ((p a : ℂ)*((z a : ℂ)*I)^k) using 1
    rw [pow_succ]
    ring
  convert HasDerivAt.sum (u := Finset.univ) (fun a _ => h a) using 1
  · funext u
    simp only [Finset.sum_apply, mul_assoc]
  · simp only [mul_assoc]

theorem projectionCharacteristic_iteratedDeriv (p z : A → ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (projectionCharacteristic p z) s =
      complexExpectation p (fun a => ((z a : ℂ)*I)^k * phase (s*z a)) := by
  induction k generalizing s with
  | zero => simp [projectionCharacteristic]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    change deriv (iteratedDeriv k (projectionCharacteristic p z)) s = _
    rw [funext ih]
    exact (projectionCharacteristicDerivative_hasDerivAt p z k s).deriv

theorem projectionCharacteristic_contDiff (p z : A → ℝ) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (projectionCharacteristic p z) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _ x
  rw [funext (projectionCharacteristic_iteratedDeriv p z m)]
  exact (projectionCharacteristicDerivative_hasDerivAt p z m x).differentiableAt

theorem projectionCharacteristic_at_zero (p z : A → ℝ) (hm : ∑ a, p a = 1) :
    projectionCharacteristic p z 0 = 1 := by
  simpa [projectionCharacteristic, complexExpectation, phase] using
    congrArg (fun x : ℝ => (x : ℂ)) hm

theorem norm_projectionCharacteristic_iteratedDeriv_le (p z : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (k : ℕ) (s : ℝ) :
    ‖iteratedDeriv k (projectionCharacteristic p z) s‖ ≤ ∑ a, p a * |z a|^k := by
  rw [projectionCharacteristic_iteratedDeriv, complexExpectation]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_phase, Complex.norm_I, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp a)]

end Paper

