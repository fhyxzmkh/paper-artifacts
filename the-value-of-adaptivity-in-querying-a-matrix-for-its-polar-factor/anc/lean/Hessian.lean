import Heat
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NoncommRing

open Matrix MeasureTheory Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Mat" => Matrix I I ℝ

def DMat (X : ℝ → Mat) (J : Mat) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => X s i j) (J i j) t

theorem DMat.product {A B : ℝ → Mat} {U V : Mat} {t : ℝ}
    (hA : DMat A U t) (hB : DMat B V t) :
    DMat (fun s => A s * B s) (U * B t + A t * V) t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (hA i k).mul (hB k j))

theorem DMat.tr {A : ℝ → Mat} {U : Mat} {t : ℝ}
    (h : DMat A U t) :
    HasDerivAt (fun s => (A s).trace) U.trace t :=
  HasDerivAt.fun_sum (fun i _ => h i i)

omit [Fintype I] in
theorem DMat.fixed (A : Mat) (t : ℝ) : DMat (fun _ => A) 0 t := by
  intro i j
  exact hasDerivAt_const t _

variable [DecidableEq I]

/-- Differentiate the identity A(s) B(s) = I. Differentiability of B
is an input, its derivative is determined by the two inverse identities. -/
theorem inverse_deriv {A B : ℝ → Mat} {U V : Mat} {t : ℝ}
    (hA : DMat A U t) (hB : DMat B V t) (hr : ∀ s, A s * B s = 1)
    (hl : B t * A t = 1) : V = -(B t * U * B t) := by
  have eq : U * B t + A t * V = 0 := by
    ext i j
    have h := hA.product hB i j
    simp_rw [hr] at h
    exact h.unique (hasDerivAt_const _ _)
  have h := congrArg (fun M => B t * M) eq
  rw [mul_add,← mul_assoc,← mul_assoc,hl,one_mul,mul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem polar_resolvent_deriv {X B : ℝ → Mat} {J V : Mat} {t : ℝ}
    (hX : DMat X J t) (hB : DMat B V t)
    (db : V = -(B t * (Jᵀ * X t + (X t)ᵀ * J) * B t)) :
    DMat (fun s => X s * B s)
     ((1-X t*B t*(X t)ᵀ)*J*B t - X t*B t*Jᵀ*(X t*B t)) t := by
  have eq := hX.product hB
  rw [db] at eq
  convert eq using 1
  noncomm_ring

/-- The Hessian of a line restriction given Jacobi's first derivative.
The inverse update is reconstructed from the differentiated identity. -/
theorem directional_hessian {X A B : ℝ → Mat} {J V : Mat} {t : ℝ}
    (hX : DMat X J t) (hB : DMat B V t)
    (hA : DMat A (Jᵀ * X t + (X t)ᵀ * J) t)
    (hr : ∀ s, A s * B s = 1) (hl : B t * A t = 1)
    :
    HasDerivAt (fun s => 2 * (Jᵀ * (X s * B s)).trace)
      (2 * ((Jᵀ * (1-X t*B t*(X t)ᵀ) * J * B t).trace -
        (((X t*B t)ᵀ*J)^2).trace)) t := by
  have h := polar_resolvent_deriv hX hB (inverse_deriv hA hB hr hl)
  have hh := (((DMat.fixed Jᵀ t).product h).tr).const_mul (2:ℝ)
  rw [Matrix.zero_mul,zero_add,mul_sub,trace_sub] at hh
  have ht : ((X t * B t)ᵀ * J)^2 = (Jᵀ * (X t*B t*Jᵀ*(X t*B t)))ᵀ := by
    simp [sq,Matrix.mul_assoc]
  rw [ht,trace_transpose]
  simpa only [Matrix.mul_assoc] using hh

/-- Interpolation for one missing coefficient, normalized as in Appendix D.
The scalar input derivative is Jacobi's formula on a line. Bounds and
integrability belong to the analytic hypotheses of the Gaussian step. -/
theorem matrix_heat {X A B V : ℝ → Mat} {J : Mat} {f : ℝ → ℝ}
    (hX : ∀ t, DMat X J t) (hB : ∀ t, DMat B (V t) t)
    (hA : ∀ t, DMat A (Jᵀ * X t + (X t)ᵀ * J) t)
    (hr : ∀ t, A t * B t = 1) (hl : ∀ t, B t * A t = 1)
    (jac : ∀ t, HasDerivAt f (2*(Jᵀ*(X t*B t)).trace) t)
    {s p M N : ℝ} (hs : 0 < s) (hp : 0 < p)
    (int : Integrable (fun x => f (√(s/p)*x)) γ)
    (bg : ∀ t, ‖2*(Jᵀ*(X t*B t)).trace‖ ≤ M) :
    let term := fun t => (Jᵀ*(1-X t*B t*(X t)ᵀ)*J*B t).trace -
                          (((X t*B t)ᵀ*J)^2).trace
    Continuous term → (∀ t, ‖2 * term t‖ ≤ N) →
    HasDerivAt (fun t => (∫ x, f (√(t/p)*x) ∂γ)/p)
      ((∫ x, term (√(s/p)*x) ∂γ)/p^2) s := by
  intro term hc bh
  have hd (t) := directional_hessian (hX t) (hB t) (hA t) hr (hl t)
  have h := normalized_heat (h:=fun t => 2 * term t) jac hd
    (continuous_const.mul hc) bg bh hs hp int
  rw [integral_const_mul] at h
  convert h using 1
  ring

end
end Polar

#print axioms Polar.DMat.product
#print axioms Polar.DMat.tr
#print axioms Polar.DMat.fixed
#print axioms Polar.inverse_deriv
#print axioms Polar.polar_resolvent_deriv
#print axioms Polar.directional_hessian
#print axioms Polar.matrix_heat
