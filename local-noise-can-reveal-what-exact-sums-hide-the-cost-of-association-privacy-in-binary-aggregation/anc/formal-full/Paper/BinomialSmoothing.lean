import Paper.ScalarRisk.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Paper.ScalarRisk

open scoped BigOperators

theorem binomialCountMass_nonneg (m k : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binomialCountMass m β k := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ.1 _))
    (pow_nonneg (sub_nonneg.mpr hβ.2) _)

/-- The probability generating function of the finite binomial count, evaluated at z. -/
theorem binomial_mgf (m : ℕ) (β z : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomialCountMass m β j * z^j =
      (1 - β + β * z)^m := by
  rw [add_comm (1 - β), add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold binomialCountMass
  rw [mul_pow]
  ring

@[simp] theorem binomialCountMass_sum (m : ℕ) (β : ℝ) :
    ∑ j ∈ Finset.range (m + 1), binomialCountMass m β j = 1 := by
  simpa only [one_pow, mul_one, sub_add_cancel] using binomial_mgf m β 1

noncomputable def binomialLowerTail (m : ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    if (j : ℝ) < m * β / 2 then binomialCountMass m β j else 0

private theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  rw [Real.exp_neg]
  calc
    _ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1/2 : ℝ)])
    _ = _ := by norm_num

private theorem binomial_negative_exponential_moment (m : ℕ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (m + 1), binomialCountMass m β j * Real.exp (-(j : ℝ) / 2)) ≤
      Real.exp (-(m * β) / 3) := by
  have hj (j : ℕ) : Real.exp (-(j : ℝ) / 2) = (Real.exp (-(1 / 2 : ℝ)))^j := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp only [hj, binomial_mgf]
  have hbase : 1 - β + β * Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(β / 3)) := by
    have hs := mul_le_mul_of_nonneg_left exp_neg_half_le hβ.1
    linarith [Real.add_one_le_exp (-(β / 3))]
  calc
    _ ≤ (Real.exp (-(β / 3))) ^ m := pow_le_pow_left₀
      (add_nonneg (sub_nonneg.mpr hβ.2) (mul_nonneg hβ.1 (Real.exp_nonneg _))) hbase _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Lower half of the mean has exponentially small binomial probability. -/
theorem binomialLowerTail_le_exp (m : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    binomialLowerTail m β ≤ Real.exp (-(m * β) / 12) := by
  unfold binomialLowerTail
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (m * β / 4) *
        (binomialCountMass m β j * Real.exp (-(j : ℝ) / 2)) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := binomialCountMass_nonneg m j hβ
      split
      · rename_i hj
        have he : 1 ≤ Real.exp (m * β / 4 + -(j : ℝ) / 2) :=
          Real.one_le_exp_iff.mpr (by linarith)
        calc
          _ = binomialCountMass m β j * 1 := by rw [mul_one]
          _ ≤ binomialCountMass m β j * Real.exp (m * β / 4 + -(j : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left he hm
          _ = _ := by rw [Real.exp_add]; ring
      · positivity
    _ ≤ Real.exp (m * β / 4) * Real.exp (-(m * β) / 3) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (binomial_negative_exponential_moment m hβ) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- E[(1+M)^(-h)] for M binomial with m trials. -/
noncomputable def binomialNegativeMoment (m : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), binomialCountMass m β j / (1 + (j : ℝ))^h

theorem binomialNegativeMoment_nonneg (m h : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binomialNegativeMoment m β h :=
  Finset.sum_nonneg fun j _ => div_nonneg (binomialCountMass_nonneg m j hβ) (by positivity)

/-- Uniform in h. The m=n-1 binomial contribution is split at half its mean. -/
theorem binomialNegativeMoment_split {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (h : ℕ) :
    binomialNegativeMoment (n - 1) β h ≤ (4 / (n * β))^h + Real.exp (-(n * β) / 24) := by
  let m := n - 1
  let c := 4 / ((n : ℝ) * β)
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ₀.le, hβ₁⟩
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : (m : ℝ) = n - 1 := by
    exact Nat.cast_sub (by omega)
  have hscale : (n : ℝ) * β / 4 ≤ m * β / 2 := by
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hβ₀.le]
  have hc₀ : 0 ≤ c := by
    unfold c
    positivity
  have hc : (n * β / 4)⁻¹ = c := by simp [c]
  unfold binomialNegativeMoment
  change (∑ j ∈ Finset.range (m + 1), binomialCountMass m β j / (1 + (j : ℝ))^h) ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1),
      ((if (j : ℝ) < m * β / 2 then binomialCountMass m β j else 0) +
        binomialCountMass m β j * c^h) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := binomialCountMass_nonneg m j hβ
      by_cases hj : (j : ℝ) < m * β / 2
      · rw [ite_eq_left hj]
        exact (div_le_self hm (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans
          (le_add_of_nonneg_right (mul_nonneg hm (pow_nonneg hc₀ _)))
      · rw [ite_eq_right hj, zero_add, div_eq_mul_inv, ← inv_pow]
        apply mul_le_mul_of_nonneg_left _ hm
        apply pow_le_pow_left₀ (by positivity)
        rw [← hc]
        exact inv_anti₀ (by positivity) (by linarith [le_of_not_gt hj])
    _ = binomialLowerTail m β + c^h := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, binomialCountMass_sum, one_mul, binomialLowerTail]
    _ = c^h + binomialLowerTail m β := add_comm _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (binomialLowerTail_le_exp m hβ).trans
      apply Real.exp_le_exp.mpr
      linarith

/-- Equivalent square-root form with constants independent of the moment order. -/
theorem sqrt_binomialNegativeMoment_split {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (h : ℕ) :
    Real.sqrt (binomialNegativeMoment (n - 1) β h) ≤
      (4 / (n * β))^((h : ℝ) / 2) + Real.exp (-(n * β) / 48) := by
  let a := 4 / ((n : ℝ) * β)
  let b := Real.exp (-((n : ℝ) * β) / 24)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := Real.exp_nonneg _
  have hsqrt_add : Real.sqrt (a^h + b) ≤ Real.sqrt (a^h) + Real.sqrt b := by
    have ha' := pow_nonneg ha h
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (add_nonneg ha' hb), add_sq, Real.sq_sqrt ha', Real.sq_sqrt hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (a^h)) (Real.sqrt_nonneg b)]
  have ha' : Real.sqrt (a^h) = a^((h : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ha]
    congr 1
    ring
  have hb' : Real.sqrt b = Real.exp (-(n * β) / 48) := by
    unfold b
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  exact (Real.sqrt_le_sqrt (binomialNegativeMoment_split hn hβ₀ hβ₁ h)).trans
    (hsqrt_add.trans_eq (congrArg₂ (· + ·) ha' hb'))

private theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (h : ℕ) :
    Real.exp (-x) ≤ (h.factorial : ℝ) / x^h := by
  have hp : 0 < x^h / (h.factorial : ℝ) := by
    exact div_pos (pow_pos hx _) (by exact_mod_cast Nat.factorial_pos h)
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ hp (Real.pow_div_factorial_le_exp x hx.le h)

/-- For fixed k, multiplying the negative-moment square root by n gives
the n^((1-k)/2) bound used after the one-row comparison lemma. -/
theorem binomialNegativeMoment_fixed_order {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) * Real.sqrt (binomialNegativeMoment (n - 1) β (k + 1)) ≤
        C * (n : ℝ)^((1 - (k : ℝ)) / 2) := by
  let h := k + 1
  let A := (4 / β)^h + (h.factorial : ℝ) * (24 / β)^h
  have hA : 0 < A := by unfold A; positivity
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : (4 / (n * β))^h = (4 / β)^h / (n : ℝ)^h := by
    rw [← div_pow]
    congr 1
    field_simp
  have h₂ : (h.factorial : ℝ) / (n * β / 24)^h = ((h.factorial : ℝ) * (24 / β)^h) / (n : ℝ)^h := by
    have hb : (n * β / 24)⁻¹ = (24 / β) / (n : ℝ) := by field_simp
    calc
      _ = (h.factorial : ℝ) * ((n * β / 24)⁻¹)^h := by rw [inv_pow, div_eq_mul_inv]
      _ = _ := by rw [hb, div_pow, ← mul_div_assoc]
  have hm : binomialNegativeMoment (n - 1) β h ≤ A / (n : ℝ)^h := by
    apply (binomialNegativeMoment_split hn hβ₀ hβ₁ h).trans
    dsimp only [A]
    rw [h₁, show -(n * β) / 24 = -(n * β / 24) by ring, add_div, ← h₂]
    exact add_le_add le_rfl (exp_neg_le_factorial_div (by positivity) h)
  have hexp : (1 - (k : ℝ)) / 2 = 1 - (h : ℝ) / 2 := by
    simp only [h, Nat.cast_add, Nat.cast_one]
    ring
  calc
    _ ≤ (n : ℝ) * Real.sqrt (A / (n : ℝ)^h) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) hn'.le
    _ = _ := by
      rw [Real.sqrt_div hA.le, Real.sqrt_eq_rpow ((n : ℝ)^h), ← Real.rpow_natCast_mul hn'.le,
        hexp, Real.rpow_sub hn', Real.rpow_one]
      rw [show (h : ℝ) * (1 / 2) = (h : ℝ) / 2 by ring]
      ring

end Paper.ScalarRisk
