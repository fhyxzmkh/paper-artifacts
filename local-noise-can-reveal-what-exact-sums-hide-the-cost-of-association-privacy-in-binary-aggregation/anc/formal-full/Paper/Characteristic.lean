import Paper.Intro
import Paper.Experiment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

noncomputable def complexExpectation {A : Type*} [Fintype A]
    (p : A → ℝ) (f : A → ℂ) : ℂ :=
  ∑ a, (p a : ℂ) * f a

theorem norm_complexExpectation_sub_le {A : Type*} [Fintype A]
    (p q : A → ℝ) (f : A → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖complexExpectation p f - complexExpectation q f‖ ≤ 2 * TV p q := by
  have hs : complexExpectation p f - complexExpectation q f =
      ∑ a, ((p a - q a : ℝ) : ℂ) * f a := by
    simp only [complexExpectation, ← Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
  rw [hs]
  calc
    _ ≤ ∑ a, ‖((p a - q a : ℝ) : ℂ) * f a‖ := norm_sum_le _ _
    _ ≤ ∑ a, |p a - q a| := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf a) (abs_nonneg (p a - q a))
    _ = _ := by unfold TV; ring

noncomputable def rowProjection (θ : Fin T → ℝ) (y : Row T) : ℝ :=
  ∑ t, θ t * sign (y t)

noncomputable def countProjection (θ : Fin T → ℝ) (k : Counts n T) : ℝ :=
  ∑ t, θ t * (signOfCounts k t : ℝ)

noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

@[simp] theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

theorem countProjection_eq (θ : Fin T → ℝ) (y : Matrix n T) :
    countProjection θ (counts y) = ∑ i, rowProjection θ (y i) := by
  have hs (t : Fin T) : (signOfCounts (counts y) t : ℝ) = ∑ i, sign (y i t) := by
    rw [signOfCounts_counts, signSums, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases y i t <;> norm_num [sign]
  simp only [countProjection, hs, Finset.mul_sum, rowProjection]
  exact Finset.sum_comm

theorem phase_countProjection_eq (θ : Fin T → ℝ) (y : Matrix n T) :
    phase (countProjection θ (counts y)) = ∏ i, phase (rowProjection θ (y i)) := by
  simp only [phase, countProjection_eq, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

noncomputable def rowCharacteristic (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) : ℂ :=
  complexExpectation (Q.weight x) (fun y => phase (rowProjection θ y))

noncomputable def aggregateCharacteristic (Q : Channel T) (θ : Fin T → ℝ) (x : Matrix n T) : ℂ :=
  complexExpectation (releaseMass Q x) (fun k => phase (countProjection θ k))

theorem aggregateCharacteristic_eq_prod (Q : Channel T) (θ : Fin T → ℝ) (x : Matrix n T) :
    aggregateCharacteristic Q θ x = ∏ i, rowCharacteristic Q θ (x i) := by
  classical
  calc
    _ = ∑ y : Matrix n T, (outputWeight Q x y : ℂ) * phase (countProjection θ (counts y)) := by
      unfold aggregateCharacteristic complexExpectation releaseMass
      simp only [Complex.ofReal_sum, Finset.sum_mul, apply_ite Complex.ofReal, Complex.ofReal_zero,
        ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      simp only [phase_countProjection_eq, outputWeight, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
        rowCharacteristic, complexExpectation]
      exact (Fintype.prod_sum (fun (i : Fin n) (u : Row T) =>
        (Q.weight (x i) u : ℂ) * phase (rowProjection θ u))).symm

theorem aggregateCharacteristic_sameTotals_bound (Q : Channel T) (θ : Fin T → ℝ)
    (x x' : Matrix n T) (h : counts x = counts x') :
    ‖aggregateCharacteristic Q θ x - aggregateCharacteristic Q θ x'‖ ≤ 2 * D Q n := by
  refine (norm_complexExpectation_sub_le _ _ _ (fun k => (norm_phase (countProjection θ k)).le)).trans ?_
  exact mul_le_mul_of_nonneg_left ((D_le_iff Q n _).1 le_rfl x x' h) (by norm_num)

end Paper