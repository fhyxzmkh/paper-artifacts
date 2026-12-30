import Paper.Intro
import Paper.Cube

open scoped BigOperators

set_option autoImplicit false

namespace Paper.FiniteCounterexample

/-- An ordered pair indexed by the two columns or the two rows. -/
def pair {α : Type*} (a b : α) : Fin 2 → α := ![a, b]

@[simp] theorem pair_zero {α : Type*} (a b : α) : pair a b 0 = a := rfl
@[simp] theorem pair_one {α : Type*} (a b : α) : pair a b 1 = b := rfl

theorem pair_eta {α : Type*} (x : Fin 2 → α) : pair (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

private def pairEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun x := pair x.1 x.2
  left_inv := pair_eta
  right_inv _ := rfl

theorem sum_pair {α β : Type*} [Fintype α] [AddCommMonoid β] (f : (Fin 2 → α) → β) :
    (∑ x, f x) = ∑ a : α, ∑ b : α, f (pair a b) := by
  let e := pairEquiv α
  calc
    _ = ∑ p : α × α, f (e.symm p) := Fintype.sum_equiv e _ _
      (fun x => congrArg f (e.symm_apply_apply x).symm)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

def integerSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem cast_integerSign (b : Bool) : (integerSign b : ℝ) = sign b := by
  cases b <;> norm_num [integerSign, sign]

/-- The Appendix C.3 kernel with common denominator 400. -/
def numerator (x y : Row 2) : ℤ :=
  4 * (5 + integerSign (x 0) * integerSign (y 0)) *
      (5 + integerSign (x 1) * integerSign (y 1)) +
    25 * (integerSign (x 0) + integerSign (x 1)) * integerSign (y 0) * integerSign (y 1)

theorem numerator_bounds (x y : Row 2) : (14 : ℤ) ≤ numerator x y ∧ numerator x y ≤ 194 := by
  rw [← pair_eta x, ← pair_eta y]
  cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> norm_num [numerator, integerSign]

private theorem numerator_mass (x : Row 2) : ∑ y, numerator x y = 400 := by
  rw [← pair_eta x, sum_pair]
  cases x 0 <;> cases x 1 <;> norm_num [numerator, integerSign, Fintype.sum_bool]

private theorem numerator_columnMass (y : Row 2) : ∑ x, numerator x y = 400 := by
  rw [← pair_eta y, sum_pair]
  cases y 0 <;> cases y 1 <;> norm_num [numerator, integerSign, Fintype.sum_bool]

noncomputable def channel : Channel 2 where
  weight x y := (numerator x y : ℝ) / 400
  nonneg x y := by
    have h : 0 ≤ numerator x y := (by decide : (0 : ℤ) ≤ 14).trans (numerator_bounds x y).1
    exact div_nonneg (by exact_mod_cast h) (by norm_num)
  mass x := by
    rw [← Finset.sum_div]
    have h : ∑ y, (numerator x y : ℝ) = 400 := by exact_mod_cast numerator_mass x
    norm_num [h]

theorem weight_formula (x y : Row 2) :
    channel.weight x y =
      ((1 + sign (x 0) * sign (y 0) / 5) * (1 + sign (x 1) * sign (y 1) / 5) +
        (sign (x 0) + sign (x 1)) * sign (y 0) * sign (y 1) / 4) / 4 := by
  change (numerator x y : ℝ) / 400 = _
  unfold numerator
  push_cast
  simp only [cast_integerSign]
  ring

theorem calibrated : Calibrated channel (fun _ => 1/5) := by
  intro t
  refine ⟨by norm_num, ?_⟩
  intro x
  rw [← pair_eta x, sum_pair]
  fin_cases t <;> cases x 0 <;> cases x 1 <;>
    norm_num [channel, numerator, integerSign, sign, Fintype.sum_bool]

theorem uniform_density (y : Row 2) : uniformOutputDensity channel y = 1 := by
  have h : ∑ x, (numerator x y : ℝ) = 400 := by exact_mod_cast numerator_columnMass y
  unfold uniformOutputDensity uniformAverage
  rw [cube_card]
  change (↑(2^2 : ℕ) : ℝ) * ((∑ x, (numerator x y : ℝ) / 400) / ↑(2^2 : ℕ)) = 1
  rw [← Finset.sum_div]
  norm_num [h]

theorem likelihood_ratio (x x' y : Row 2) : channel.weight x y / channel.weight x' y ≤ 97/7 := by
  have hi : (numerator x y : ℝ) ≤ 194 := by exact_mod_cast (numerator_bounds x y).2
  have hj : (14 : ℝ) ≤ numerator x' y := by exact_mod_cast (numerator_bounds x' y).1
  have hpos : 0 < (numerator x' y : ℝ) / 400 := by linarith
  change (numerator x y : ℝ) / 400 / ((numerator x' y : ℝ) / 400) ≤ 97/7
  apply (div_le_iff₀ hpos).2
  linarith

theorem likelihood_ratio_attained :
    ∃ x x' y, channel.weight x y / channel.weight x' y = 97/7 := by
  refine ⟨pair true true, pair false false, pair true true, ?_⟩
  norm_num [channel, numerator, integerSign]

/-- Released count mass numerator, with common denominator 400². -/
def releaseNumerator (x : Matrix 2 2) (k : Counts 2 2) : ℤ :=
  ∑ y : Matrix 2 2, if counts y = k then numerator (x 0) (y 0) * numerator (x 1) (y 1) else 0

theorem release_eq (x : Matrix 2 2) (k : Counts 2 2) :
    releaseMass channel x k = (releaseNumerator x k : ℝ) / 160000 := by
  unfold releaseMass releaseNumerator
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : counts y = k
  · simp only [h, ite_true, outputWeight, Fin.prod_univ_two, channel]
    ring
  · simp [h]

def tvNumerator (x y : Matrix 2 2) : ℤ :=
  ∑ k : Counts 2 2, |releaseNumerator x k - releaseNumerator y k|

theorem TV_eq (x y : Matrix 2 2) :
    TV (releaseMass channel x) (releaseMass channel y) = (tvNumerator x y : ℝ) / 320000 := by
  unfold TV tvNumerator
  simp_rw [release_eq, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 160000)]
  push_cast
  rw [← Finset.sum_div, div_div]
  norm_num

private theorem tv_cap : ∀ x y : Matrix 2 2, counts x = counts y → tvNumerator x y ≤ 43000 := by
  decide +kernel

private def diagonal : Matrix 2 2 := pair (pair false false) (pair true true)
private def antidiagonal : Matrix 2 2 := pair (pair false true) (pair true false)

theorem leakage : D channel 2 = 43/320 := by
  apply le_antisymm
  · apply (D_le_iff _ _ _).2
    intro x y h
    rw [TV_eq]
    have hf : (tvNumerator x y : ℝ) ≤ 43000 := by exact_mod_cast tv_cap x y h
    linarith
  · have hc : counts diagonal = counts antidiagonal := by decide +kernel
    have hv : tvNumerator diagonal antidiagonal = 43000 := by decide +kernel
    have hd := (D_le_iff channel 2 (D channel 2)).1 le_rfl diagonal antidiagonal hc
    rw [TV_eq, hv] at hd
    norm_num at hd
    exact hd

end Paper.FiniteCounterexample
