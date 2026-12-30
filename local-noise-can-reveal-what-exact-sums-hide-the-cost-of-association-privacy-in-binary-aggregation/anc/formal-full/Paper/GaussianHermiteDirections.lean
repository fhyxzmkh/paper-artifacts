import Paper.MomentSupportVector
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Polynomial ProbabilityTheory
open scoped BigOperators Polynomial NNReal

noncomputable abbrev standardGaussian : Measure ℝ := gaussianReal 0 1

noncomputable def realHermitePolynomial (j : ℕ) : ℝ[X] :=
  (Polynomial.hermite j).map (Int.castRingHom ℝ)

theorem realHermitePolynomial_coeff_degree (j : ℕ) : (realHermitePolynomial j).coeff j = 1 := by
  rw [realHermitePolynomial, Polynomial.coeff_map, Polynomial.coeff_hermite_self]
  simp

theorem realHermitePolynomial_coeff_eq_zero {i j : ℕ} (hij : i < j) :
    (realHermitePolynomial i).coeff j = 0 := by
  rw [realHermitePolynomial, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
  simpa only [Polynomial.natDegree_hermite] using hij

theorem hermite_sum_ne_constant {k : ℕ} (a : Fin k → ℝ) (ha : ∃ j, a j ≠ 0) (b : ℝ) :
    (∑ j, a j • realHermitePolynomial (j.val+1)) ≠ Polynomial.C b := by
  classical
  let S := (Finset.univ : Finset (Fin k)).filter (fun j => a j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ := ha
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  let j := S.max' hS
  have hj : a j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  intro h
  have hc := congrArg (Polynomial.lcoeff ℝ (j.val+1)) h
  rw [map_sum] at hc
  simp only [map_smul,smul_eq_mul,Polynomial.lcoeff_apply,Polynomial.coeff_C,
    Nat.succ_ne_zero,ite_false] at hc
  rw [Finset.sum_eq_single j] at hc
  · exact hj (by simpa only [realHermitePolynomial_coeff_degree,mul_one] using hc)
  · intro i _ hi
    by_cases h0 : a i = 0
    · rw [h0,zero_mul]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i,h0⟩
      have hij : i < j := lt_of_le_of_ne (Finset.le_max' S i hiS) hi
      exact mul_eq_zero_of_right _ (realHermitePolynomial_coeff_eq_zero
        (Nat.add_lt_add_right hij 1))
  · simp

theorem l2HermiteObservable_not_constant {k : ℕ}
    (f : Fin k → Lp ℝ 2 standardGaussian)
    (hf : ∀ j, (fun x => f j x) =ᵐ[standardGaussian]
      (fun x => (realHermitePolynomial (j.val+1)).eval x))
    (l : StrongDual ℝ (Fin k → ℝ)) (hl : l ≠ 0) (b : ℝ) :
    ¬ (fun x => l2LinearObservable f l x) =ᵐ[standardGaussian] (fun _ => b) := by
  classical
  let a (j : Fin k) := l (Pi.single j 1)
  have ha : ∃ j, a j ≠ 0 := by
    by_contra! hz
    apply hl
    ext x
    rw [dual_apply_eq_sum_single]
    change (∑ j, x j*a j) = 0
    simp [hz]
  let p : ℝ[X] := ∑ j, a j • realHermitePolynomial (j.val+1)
  have hcoe (S : Finset (Fin k)) :
      (fun x => (∑ j ∈ S, a j • f j) x) =ᵐ[standardGaussian]
        fun x => ∑ j ∈ S, a j*((realHermitePolynomial (j.val+1)).eval x) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ (2 : ENNReal) standardGaussian).mono (fun _ hx => hx)
    | insert i S hi hS =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (a i • f i) (∑ j ∈ S, a j • f j),
        Lp.coeFn_smul (a i) (f i), hf i,hS] with x h₁ h₂ h₃ h₄
      rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄,Finset.sum_insert hi]
  have hp : (fun x => l2LinearObservable f l x) =ᵐ[standardGaussian] fun x => p.eval x := by
    filter_upwards [hcoe Finset.univ] with x hx
    have heval : l2LinearObservable f l = ∑ j, a j • f j := by
      unfold l2LinearObservable a
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (· • f j)
      apply congrArg l
      funext i
      by_cases h : i = j
      · subst i
        simp
      · simp [h]
    rw [heval,hx]
    change _ = (Polynomial.evalRingHom x) p
    unfold p
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change a j*(realHermitePolynomial (j.val+1)).eval x =
      (a j • realHermitePolynomial (j.val+1)).eval x
    rw [Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C]
  intro hconst
  have hAE : (fun x => p.eval x) =ᵐ[volume] (fun _ => b) :=
    (gaussianReal_absolutelyContinuous' (0 : ℝ) (show (1 : ℝ≥0) ≠ 0 by norm_num)).ae_eq
      (hp.symm.trans hconst)
  have he := (p.continuous.ae_eq_iff_eq volume continuous_const).mp hAE
  apply hermite_sum_ne_constant a ha b
  change p = Polynomial.C b
  apply Polynomial.eq_of_infinite_eval_eq
  have hU : {x : ℝ | p.eval x = (Polynomial.C b).eval x} = univ := by
    apply Set.eq_univ_of_forall
    intro x
    change p.eval x = (Polynomial.C b).eval x
    rw [Polynomial.eval_C]
    exact congrFun he x
  rw [hU]
  exact infinite_univ

end Paper

