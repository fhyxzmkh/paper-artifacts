import Paper.Model
import Mathlib.Order.ConditionallyCompleteLattice.Finset

set_option autoImplicit false

namespace Paper

section Tests

variable {α : Type*} [Fintype α]

theorem TV_triangle (p q r : α → ℝ) : TV p r ≤ TV p q + TV q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => abs_sub_le (p a) (q a) (r a)
  rw [Finset.sum_add_distrib] at h
  unfold TV
  linarith

theorem TV_eq_sum_posPart (p q : α → ℝ) (hm : (∑ a, p a) = ∑ a, q a) :
    TV p q = ∑ a, max 0 (p a - q a) := by
  have hterm (a : α) : |p a - q a| = 2 * max 0 (p a - q a) - (p a - q a) := by
    rcases le_total 0 (p a - q a) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]
      ring
    · rw [abs_of_nonpos h, max_eq_left h]
      ring
  simp only [TV, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
  ring

noncomputable def acceptance (p a : α → ℝ) : ℝ := ∑ z, p z * a z

theorem acceptance_sub_le_TV (p q a : α → ℝ) (hm : (∑ z, p z) = ∑ z, q z)
    (ha : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) : acceptance p a - acceptance q a ≤ TV p q := by
  rw [TV_eq_sum_posPart _ _ hm]
  simp only [acceptance, ← Finset.sum_sub_distrib, ← sub_mul]
  apply Finset.sum_le_sum
  intro z _
  rcases le_total 0 (p z - q z) with h | h
  · rw [max_eq_right h]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha z).2 h
  · rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg h (ha z).1

theorem TV_symm (p q : α → ℝ) : TV p q = TV q p := by
  simp only [TV, abs_sub_comm (p _) (q _)]

theorem abs_acceptance_sub_le_TV (p q a : α → ℝ) (hm : (∑ z, p z) = ∑ z, q z)
    (ha : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) : |acceptance p a - acceptance q a| ≤ TV p q := by
  refine abs_le.mpr ⟨?_, acceptance_sub_le_TV p q a hm ha⟩
  have h := acceptance_sub_le_TV q p a hm.symm ha
  rw [TV_symm q p] at h
  linarith

noncomputable def equalPriorAccuracy (p q a : α → ℝ) : ℝ :=
  (acceptance p a + acceptance q (fun z => 1 - a z)) / 2

private theorem equalPriorAccuracy_eq (p q a : α → ℝ) (hqm : ∑ z, q z = 1) :
    equalPriorAccuracy p q a = (1 + (acceptance p a - acceptance q a)) / 2 := by
  have h : acceptance q (fun z => 1 - a z) = 1 - acceptance q a := by
    simp [acceptance, mul_sub, Finset.sum_sub_distrib, hqm]
  rw [equalPriorAccuracy, h]
  ring

theorem equalPriorAccuracy_le (p q a : α → ℝ) (hpm : ∑ z, p z = 1) (hqm : ∑ z, q z = 1)
    (ha : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) :
    equalPriorAccuracy p q a ≤ (1 + TV p q) / 2 := by
  have h := acceptance_sub_le_TV p q a (hpm.trans hqm.symm) ha
  rw [equalPriorAccuracy_eq p q a hqm]
  linarith

theorem exists_optimal_deterministic_test (p q : α → ℝ)
    (hpm : ∑ z, p z = 1) (hqm : ∑ z, q z = 1) :
    ∃ a : α → Bool, equalPriorAccuracy p q (fun z => if a z then 1 else 0) = (1 + TV p q) / 2 := by
  classical
  let a : α → Bool := fun z => decide (0 ≤ p z - q z)
  refine ⟨a, ?_⟩
  rw [equalPriorAccuracy_eq _ _ _ hqm, TV_eq_sum_posPart _ _ (hpm.trans hqm.symm)]
  congr 2
  simp only [acceptance, ← Finset.sum_sub_distrib, ← sub_mul, a]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : 0 ≤ p z - q z
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

end Tests

section Simulation

variable {n T : ℕ}

theorem D_le_iff (Q : Channel T) (n : ℕ) (δ : ℝ) :
    D Q n ≤ δ ↔ ∀ x x' : Matrix n T, counts x = counts x' →
      TV (releaseMass Q x) (releaseMass Q x') ≤ δ := by
  constructor
  · intro h x x' he
    exact (le_csSup (sameTotalsTV_bddAbove Q n) ⟨x, x', he, rfl⟩).trans h
  · intro h
    apply csSup_le (sameTotalsTV_nonempty Q n)
    rintro _ ⟨x, x', he, rfl⟩
    exact h x x' he

structure ReleaseSimulator (n T : ℕ) where
  mass : Counts n T → Counts n T → ℝ
  nonneg : ∀ k z, 0 ≤ mass k z
  sum_mass : ∀ k, ∑ z, mass k z = 1

private noncomputable def representative (k : Counts n T) : Matrix n T :=
  open scoped Classical in
  if h : ∃ x : Matrix n T, counts x = k then h.choose else fun _ _ => false

private theorem representative_counts (x : Matrix n T) :
    counts (representative (counts x)) = counts x := by
  classical
  have h : ∃ y : Matrix n T, counts y = counts x := ⟨x, rfl⟩
  rw [representative, dite_eq_left h]
  exact h.choose_spec

noncomputable def representativeSimulator (Q : Channel T) (n : ℕ) : ReleaseSimulator n T where
  mass k := releaseMass Q (representative k)
  nonneg k := releaseMass_nonneg Q (representative k)
  sum_mass k := releaseMass_sum Q (representative k)

theorem representativeSimulator_error (Q : Channel T) (δ : ℝ) (h : D Q n ≤ δ) (x : Matrix n T) :
    TV (releaseMass Q x) ((representativeSimulator Q n).mass (counts x)) ≤ δ :=
  (D_le_iff Q n δ).1 h x (representative (counts x)) (representative_counts x).symm

theorem D_le_twice_of_simulator (Q : Channel T) (p : ReleaseSimulator n T) (δ : ℝ)
    (h : ∀ x : Matrix n T, TV (releaseMass Q x) (p.mass (counts x)) ≤ δ) :
    D Q n ≤ 2 * δ := by
  apply (D_le_iff Q n _).2
  intro x x' he
  have htriangle := TV_triangle (releaseMass Q x) (p.mass (counts x)) (releaseMass Q x')
  rw [TV_symm (p.mass (counts x)) (releaseMass Q x')] at htriangle
  have hx := h x
  rw [he] at hx htriangle
  linarith [h x']

theorem simulated_acceptance_error (Q : Channel T) (p : ReleaseSimulator n T) (δ : ℝ)
    (h : ∀ x : Matrix n T, TV (releaseMass Q x) (p.mass (counts x)) ≤ δ) (x : Matrix n T)
    (a : Counts n T → ℝ) (ha : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) :
    |acceptance (releaseMass Q x) a - acceptance (p.mass (counts x)) a| ≤ δ :=
  (abs_acceptance_sub_le_TV _ _ a
    ((releaseMass_sum Q x).trans (p.sum_mass (counts x)).symm) ha).trans (h x)

theorem D_attained (Q : Channel T) (n : ℕ) :
    ∃ x x' : Matrix n T, counts x = counts x' ∧
      D Q n = TV (releaseMass Q x) (releaseMass Q x') := by
  have hf : (sameTotalsTV Q n).Finite := by
    let f (p : Matrix n T × Matrix n T) := TV (releaseMass Q p.1) (releaseMass Q p.2)
    apply (Set.finite_range f).subset
    rintro _ ⟨x, x', _, rfl⟩
    exact ⟨(x, x'), rfl⟩
  exact (sameTotalsTV_nonempty Q n).csSup_mem hf

theorem exists_worstPair_optimal_test (Q : Channel T) (n : ℕ) :
    ∃ x x' : Matrix n T, counts x = counts x' ∧
      ∃ a : Counts n T → Bool,
        equalPriorAccuracy (releaseMass Q x) (releaseMass Q x')
          (fun z => if a z then 1 else 0) = (1 + D Q n) / 2 := by
  obtain ⟨x, x', hcounts, hD⟩ := D_attained Q n
  refine ⟨x, x', hcounts, ?_⟩
  rw [hD]
  exact exists_optimal_deterministic_test _ _ (releaseMass_sum Q x) (releaseMass_sum Q x')

theorem equalTotals_test_accuracy_le (Q : Channel T) {x x' : Matrix n T}
    (hcounts : counts x = counts x') (a : Counts n T → ℝ)
    (ha : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) :
    equalPriorAccuracy (releaseMass Q x) (releaseMass Q x') a ≤ (1 + D Q n) / 2 := by
  have h := (D_le_iff Q n (D Q n)).1 le_rfl x x' hcounts
  have hacc := equalPriorAccuracy_le _ _ a (releaseMass_sum Q x) (releaseMass_sum Q x') ha
  linarith

end Simulation

end Paper