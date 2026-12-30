import Paper.Intro
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Paper

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def pushMass (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  open scoped Classical in
  ∑ a, if f a = b then p a else 0

theorem TV_pushMass_le (f : α → β) (p q : α → ℝ) :
    TV (pushMass f p) (pushMass f q) ≤ TV p q := by
  classical
  have ht (b : β) : pushMass f p b - pushMass f q b =
      ∑ a, if f a = b then p a - q a else 0 := by
    unfold pushMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f a = b <;> simp [h]
  have hs : ∑ b, |pushMass f p b - pushMass f q b| ≤
      ∑ b, ∑ a, if f a = b then |p a - q a| else 0 := by
    apply Finset.sum_le_sum
    intro b _
    rw [ht]
    have h := Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (f := fun a => if f a = b then p a - q a else 0)
    simpa only [apply_ite abs, abs_zero] using h
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  exact div_le_div_of_nonneg_right hs (by norm_num)

theorem TV_joint_conditional (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (p q : α → β → ℝ) :
    TV (fun z : α × β => w z.1 * p z.1 z.2) (fun z => w z.1 * q z.1 z.2) =
      ∑ a, w a * TV (p a) (q a) := by
  simp only [TV, Fintype.sum_prod_type, ← mul_sub, abs_mul, abs_of_nonneg (hw _),
    ← Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_div_assoc]

theorem TV_mixture_le (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (p q : α → β → ℝ) :
    TV (fun b => ∑ a, w a * p a b) (fun b => ∑ a, w a * q a b) ≤
      ∑ a, w a * TV (p a) (q a) := by
  classical
  have hm (r : α → β → ℝ) :
      pushMass (Prod.snd : α × β → β) (fun z => w z.1 * r z.1 z.2) =
        fun b => ∑ a, w a * r a b := by
    funext b
    simp [pushMass, Fintype.sum_prod_type]
  rw [← hm p, ← hm q, ← TV_joint_conditional w hw p q]
  exact TV_pushMass_le _ _ _

theorem TV_le_half_sqrt_secondMoment {p q w g : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hd : ∀ a, p a - q a = w a * g a) :
    TV p q ≤ Real.sqrt (∑ a, w a * (g a) ^ 2) / 2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun a => Real.sqrt (w a)) (g := fun a => Real.sqrt (w a) * |g a|)
  have hterm (a : α) : Real.sqrt (w a) * (Real.sqrt (w a) * |g a|) = w a * |g a| := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw a)]
  simp only [hterm, mul_pow, Real.sq_sqrt (hw _), sq_abs, hm, one_mul] at hs
  have hnonneg : 0 ≤ ∑ a, w a * |g a| :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (abs_nonneg _)
  have hsq : 0 ≤ ∑ a, w a * (g a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  have hs' : ∑ a, w a * |g a| ≤ Real.sqrt (∑ a, w a * (g a) ^ 2) := by
    apply (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).1
    simpa only [Real.sq_sqrt hsq] using hs
  unfold TV
  simp only [hd, abs_mul, abs_of_nonneg (hw _)]
  exact div_le_div_of_nonneg_right hs' (by norm_num)

theorem TV_chain (p : ℕ → α → ℝ) (n : ℕ) :
    TV (p 0) (p n) ≤ ∑ j ∈ Finset.range n, TV (p j) (p (j + 1)) := by
  induction n with
  | zero => simp [TV]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (TV_triangle (p 0) (p n) (p (n + 1))).trans (add_le_add ih le_rfl)

theorem TV_chain_le_uniform (p : ℕ → α → ℝ) (n : ℕ) (b : ℝ)
    (h : ∀ j < n, TV (p j) (p (j + 1)) ≤ b) :
    TV (p 0) (p n) ≤ (n : ℝ) * b := by
  refine (TV_chain p n).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun j hj => h j (Finset.mem_range.mp hj))
  simpa using hs

end Paper