import ExactHiding
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic

/-! Finite statistical experiment used in the frozen paper. -/

set_option autoImplicit false

namespace Paper

abbrev Row (T : ℕ) := ExactHiding.Row (Fin T)
abbrev Matrix (n T : ℕ) := Fin n → Row T
abbrev Counts (n T : ℕ) := Fin T → Fin (n + 1)

variable {n T : ℕ}

structure Channel (T : ℕ) where
  weight : Row T → Row T → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  mass : ∀ x, ∑ y, weight x y = 1

def countPos (x : Matrix n T) (t : Fin T) : ℕ :=
  (Finset.univ.filter fun i => x i t = true).card

theorem countPos_le (x : Matrix n T) (t : Fin T) : countPos x t ≤ n := by
  simpa [countPos] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => x i t = true)

def counts (x : Matrix n T) : Counts n T :=
  fun t => ⟨countPos x t, Nat.lt_succ_of_le (countPos_le x t)⟩

@[simp] theorem counts_val (x : Matrix n T) (t : Fin T) : (counts x t).val = countPos x t :=
  rfl

def sign (b : Bool) : ℝ := if b then 1 else -1

def signSums (x : Matrix n T) (t : Fin T) : ℤ :=
  ∑ i, if x i t then 1 else -1

theorem signSums_eq_countPos (x : Matrix n T) (t : Fin T) :
    signSums x t = 2 * (countPos x t : ℤ) - (n : ℤ) := by
  classical
  have hterm (i : Fin n) :
      (if x i t then (1 : ℤ) else -1) = (if x i t then 2 else 0) - 1 := by
    cases x i t <;> decide
  simp only [signSums, hterm, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  simp [countPos, mul_comm]

theorem signSums_eq_iff_counts_eq (x x' : Matrix n T) :
    signSums x = signSums x' ↔ counts x = counts x' := by
  constructor
  · intro h
    funext t
    apply Fin.ext
    have ht := congrFun h t
    simp only [signSums_eq_countPos] at ht
    change countPos x t = countPos x' t
    omega
  · intro h
    funext t
    have ht := congrArg Fin.val (congrFun h t)
    simp only [counts_val] at ht
    simp [signSums_eq_countPos, ht]

noncomputable def PureLDP (Q : Channel T) (ε : ℝ) : Prop :=
  ∀ x x' y, Q.weight x y ≤ Real.exp ε * Q.weight x' y

noncomputable def ApproxLDP (Q : Channel T) (ε δ₀ : ℝ) : Prop :=
  ∀ x x' (event : Finset (Row T)),
    ∑ y ∈ event, Q.weight x y ≤ Real.exp ε * (∑ y ∈ event, Q.weight x' y) + δ₀

def Calibrated (Q : Channel T) (μ : Fin T → ℝ) : Prop :=
  ∀ t, 0 < μ t ∧ ∀ x, ∑ y, Q.weight x y * sign (y t) = μ t * sign (x t)

noncomputable def outputWeight (Q : Channel T) (x y : Matrix n T) : ℝ :=
  ∏ i, Q.weight (x i) (y i)

theorem outputWeight_nonneg (Q : Channel T) (x y : Matrix n T) :
    0 ≤ outputWeight Q x y :=
  Finset.prod_nonneg fun i _ => Q.nonneg (x i) (y i)

@[simp] theorem outputWeight_sum (Q : Channel T) (x : Matrix n T) :
    ∑ y, outputWeight Q x y = 1 := by
  classical
  unfold outputWeight
  rw [← Fintype.prod_sum]
  simp [Q.mass]

noncomputable def releaseMass (Q : Channel T) (x : Matrix n T) (k : Counts n T) : ℝ :=
  open scoped Classical in
  ∑ y, if counts y = k then outputWeight Q x y else 0

theorem releaseMass_nonneg (Q : Channel T) (x : Matrix n T) (k : Counts n T) :
    0 ≤ releaseMass Q x k := by
  unfold releaseMass
  exact Finset.sum_nonneg fun y _ => by split <;> simp [outputWeight_nonneg]

@[simp] theorem releaseMass_sum (Q : Channel T) (x : Matrix n T) :
    ∑ k, releaseMass Q x k = 1 := by
  classical
  unfold releaseMass
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using outputWeight_sum Q x

noncomputable def TV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

theorem TV_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ TV p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem TV_eq_zero_iff {α : Type*} [Fintype α] (p q : α → ℝ) :
    TV p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hz : ∑ a, |p a - q a| = 0 := by
      simpa [TV, div_eq_zero_iff] using h
    funext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => abs_nonneg (p b - q b))).1
      hz a (Finset.mem_univ a)
    exact sub_eq_zero.mp (abs_eq_zero.mp ha)
  · rintro rfl
    simp [TV]

theorem TV_le_one_of_mass {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpm : ∑ a, p a = 1) (hqm : ∑ a, q a = 1) : TV p q ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    (abs_le.mpr ⟨by linarith [hp a], by linarith [hq a]⟩ :
      |p a - q a| ≤ p a + q a)
  rw [Finset.sum_add_distrib, hpm, hqm] at h
  unfold TV
  linarith

def sameTotalsTV (Q : Channel T) (n : ℕ) : Set ℝ :=
  {v | ∃ x x' : Matrix n T, counts x = counts x' ∧ v = TV (releaseMass Q x) (releaseMass Q x')}

theorem sameTotalsTV_nonempty (Q : Channel T) (n : ℕ) :
    (sameTotalsTV Q n).Nonempty := by
  let x : Matrix n T := fun _ _ => false
  exact ⟨_, x, x, rfl, rfl⟩

theorem sameTotalsTV_bddAbove (Q : Channel T) (n : ℕ) : BddAbove (sameTotalsTV Q n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, x', _, rfl⟩
  exact TV_le_one_of_mass _ _ (releaseMass_nonneg Q x) (releaseMass_nonneg Q x')
    (releaseMass_sum Q x) (releaseMass_sum Q x')

noncomputable def D (Q : Channel T) (n : ℕ) : ℝ := sSup (sameTotalsTV Q n)

theorem D_eq_zero_iff (Q : Channel T) (n : ℕ) :
    D Q n = 0 ↔ ∀ x x' : Matrix n T, counts x = counts x' → releaseMass Q x = releaseMass Q x' := by
  constructor
  · intro h x x' hxx'
    apply (TV_eq_zero_iff _ _).mp
    apply le_antisymm _ (TV_nonneg _ _)
    exact h ▸ le_csSup (sameTotalsTV_bddAbove Q n) ⟨x, x', hxx', rfl⟩
  · intro h
    apply le_antisymm
    · apply csSup_le (sameTotalsTV_nonempty Q n)
      rintro _ ⟨x, x', hxx', rfl⟩
      exact le_of_eq ((TV_eq_zero_iff _ _).mpr (h x x' hxx'))
    · let x : Matrix n T := fun _ _ => false
      have hz : TV (releaseMass Q x) (releaseMass Q x) = 0 := (TV_eq_zero_iff _ _).mpr rfl
      exact hz ▸ le_csSup (sameTotalsTV_bddAbove Q n) ⟨x, x, rfl, rfl⟩

def Hides (Q : Channel T) (n : ℕ) : Prop :=
  ExactHiding.Hides Finset.univ Q.weight n

noncomputable def expect (Q : Channel T) (x : Matrix n T) (f : Counts n T → ℝ) : ℝ :=
  ∑ k, releaseMass Q x k * f k

theorem expect_eq_sum_outputWeight (Q : Channel T) (x : Matrix n T) (f : Counts n T → ℝ) :
    expect Q x f = ∑ y, outputWeight Q x y * f (counts y) := by
  classical
  simp only [expect, releaseMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

noncomputable def fractionPos (x : Matrix n T) (t : Fin T) : ℝ :=
  (countPos x t : ℝ) / (n : ℝ)

theorem fractionPos_nonneg (x : Matrix n T) (t : Fin T) : 0 ≤ fractionPos x t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fractionPos_le_one (x : Matrix n T) (t : Fin T) : fractionPos x t ≤ 1 := by
  by_cases hn : n = 0
  · simp [fractionPos, hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact (div_le_one hn').2 (by exact_mod_cast countPos_le x t)

noncomputable def loss (Q : Channel T) (x : Matrix n T) (t : Fin T)
    (d : Counts n T → ℝ) : ℝ :=
  expect Q x (fun k => (d k - fractionPos x t) ^ 2)

abbrev JointDecoder (n T : ℕ) := Fin T → Counts n T → ℝ
abbrev CoordinateDecoder (n T : ℕ) := Fin T → Fin (n + 1) → ℝ

noncomputable def jointRisk (n : ℕ) (Q : Channel T) : ℝ :=
  ⨅ d : JointDecoder n T, ⨆ t : Fin T, ⨆ x : Matrix n T, loss Q x t (d t)

noncomputable def coordinateRisk (n : ℕ) (Q : Channel T) : ℝ :=
  ⨅ d : CoordinateDecoder n T, ⨆ t : Fin T, ⨆ x : Matrix n T, loss Q x t (fun k => d t (k t))

noncomputable def uniformAverage (Q : Channel T) (y : Row T) : ℝ :=
  (∑ x, Q.weight x y) / (Fintype.card (Row T) : ℝ)

noncomputable def uniformOutputDensity (Q : Channel T) (y : Row T) : ℝ :=
  (Fintype.card (Row T) : ℝ) * uniformAverage Q y

noncomputable def densityL2 (Q : Channel T) : ℝ :=
  Real.sqrt ((∑ y, (uniformOutputDensity Q y) ^ 2) / (Fintype.card (Row T) : ℝ))

noncomputable def Regular (Q : Channel T) (γ B : ℝ) : Prop :=
  (∀ y, γ ≤ uniformOutputDensity Q y) ∧ densityL2 Q ≤ B

structure MaskLaw (T : ℕ) where
  weight : Row T → ℝ
  nonneg : ∀ u, 0 ≤ weight u
  mass : ∑ u, weight u = 1

def maskWith (x y : Row T) : Row T := fun t => Bool.xor (Bool.xor (x t) (y t)) true

theorem maskWith_involutive (x : Row T) : Function.Involutive (maskWith x) := by
  intro y
  funext t
  unfold maskWith
  cases x t <;> cases y t <;> decide

noncomputable def maskEquiv (x : Row T) : Row T ≃ Row T :=
  (maskWith_involutive x).toPerm _

noncomputable def MaskLaw.channel (q : MaskLaw T) : Channel T where
  weight x y := q.weight (maskWith x y)
  nonneg x y := q.nonneg (maskWith x y)
  mass x := (Fintype.sum_equiv (maskEquiv x) (fun y => q.weight (maskWith x y)) q.weight
    (fun _ => rfl)).trans q.mass

end Paper