import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

open scoped BigOperators Polynomial
open Polynomial

private theorem norm_coeff_mul_linear_le {p : ℂ[X]} {c : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hp : ∀ k, ‖p.coeff k‖ ≤ B) (k : ℕ) :
    ‖(p*(X-C c)).coeff k‖ ≤ B*(1+‖c‖) := by
  cases k with
  | zero =>
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, zero_sub, norm_neg, coeff_mul_C, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hp 0) (norm_nonneg c)).trans (by nlinarith)
  | succ k =>
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    calc
      _ ≤ ‖p.coeff k‖ + ‖p.coeff (k+1) * c‖ := norm_sub_le _ _
      _ ≤ B + B*‖c‖ := by
        rw [norm_mul]
        exact add_le_add (hp k) (mul_le_mul_of_nonneg_right (hp (k+1)) (norm_nonneg c))
      _ = _ := by ring

theorem norm_coeff_prod_linear_le {α : Type*} [DecidableEq α] (A : Finset α)
    (x : α → ℂ) (k : ℕ) :
    ‖(∏ a ∈ A, (X-C (x a))).coeff k‖ ≤ ∏ a ∈ A, (1+‖x a‖) := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    split <;> simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_comm (X-C (x a)), mul_comm (1+‖x a‖)]
    exact norm_coeff_mul_linear_le (Finset.prod_nonneg (fun j _ => by positivity)) ih k

theorem grid_abs_sub_product (L i : ℕ) (hi : i ≤ L) :
    (∏ j ∈ (Finset.range (L+1)).erase i, |(i : ℝ)-(j : ℝ)|) =
      (i.factorial : ℝ)*((L-i).factorial : ℝ) := by
  classical
  induction L generalizing i with
  | zero =>
    have hir : i = 0 := by omega
    subst i
    simp
  | succ L ih =>
    by_cases hi' : i ≤ L
    · have hsets : (Finset.range (L+1+1)).erase i =
          insert (L+1) ((Finset.range (L+1)).erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hmem : L+1 ∉ (Finset.range (L+1)).erase i := by simp
      rw [hsets, Finset.prod_insert hmem, ih i hi',
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (show i ≤ L+1 by omega)))]
      rw [show L+1-i = L-i+1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub hi']
      ring
    · have heq : i = L+1 := by omega
      subst i
      have hsets : (Finset.range (L+1+1)).erase (L+1) = Finset.range (L+1) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [hsets, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      calc
        _ = ∏ j ∈ Finset.range (L+1), |((L+1 : ℕ) : ℝ)-((L+1-1-j : ℕ) : ℝ)| :=
          (Finset.prod_range_reflect (fun j => |((L+1 : ℕ) : ℝ)-(j : ℝ)|) (L+1)).symm
        _ = ∏ j ∈ Finset.range (L+1), ((j+1 : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hj' : j ≤ L := by have := Finset.mem_range.mp hj; omega
          rw [show L+1-1-j = L-j by omega, Nat.cast_sub hj', abs_of_nonneg (by
            push_cast
            linarith [show 0 ≤ (j : ℝ) from Nat.cast_nonneg _])]
          push_cast
          ring
        _ = _ := by exact_mod_cast (Nat.factorial_eq_prod_range_add_one (L+1)).symm

noncomputable def equallySpacedNode (s : ℝ) (L i : ℕ) : ℂ :=
  ((s/(L : ℝ)*(i : ℝ) : ℝ) : ℂ)

theorem equallySpacedNode_real_mem {s : ℝ} (hs : 0 < s) {L i : ℕ}
    (hL : 0 < L) (hi : i ≤ L) :
    s/(L : ℝ)*(i : ℝ) ∈ Set.Icc 0 s := by
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast hi
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ s/(L : ℝ)*(L : ℝ) := mul_le_mul_of_nonneg_left hi' (by positivity)
    _ = _ := div_mul_cancel₀ s hL₀.ne'

theorem equallySpacedNode_injective {s : ℝ} (hs : 0 < s) {L : ℕ}
    (hL : 0 < L) : Function.Injective (equallySpacedNode s L) := by
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  intro i j h
  have hh : s/(L : ℝ)*(i : ℝ) = s/(L : ℝ)*(j : ℝ) :=
    Complex.ofReal_injective h
  exact_mod_cast (mul_left_cancel₀ (div_pos hs hL₀).ne' hh)

private theorem norm_sub_equallySpacedNode {s : ℝ} (hs : 0 < s) {L : ℕ} (hL : 0 < L)
    (i j : ℕ) :
    ‖equallySpacedNode s L i - equallySpacedNode s L j‖ = s/(L : ℝ)*|(i : ℝ)-(j : ℝ)| := by
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold equallySpacedNode
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg hs.le hL₀.le)]

private theorem grid_dist_product {s : ℝ} (hs : 0 < s) {L i : ℕ} (hL : 0 < L) (hi : i ≤ L) :
    (∏ j ∈ (Finset.range (L+1)).erase i, ‖equallySpacedNode s L i - equallySpacedNode s L j‖) =
      (s/(L : ℝ))^L * ((i.factorial : ℝ)*((L-i).factorial : ℝ)) := by
  have hm : i ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
  simp only [norm_sub_equallySpacedNode hs hL, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem hm, Finset.card_range, Nat.add_sub_cancel, grid_abs_sub_product L i hi]

/-- Absolute coefficient bound at a single Lagrange node with the paper's
equally spaced grid and the stated exponential interpolation factor. -/
theorem equallySpaced_lagrange_coeff_le {s : ℝ} (hs : 0 < s) {L i : ℕ}
    (hL : 0 < L) (hi : i ≤ L) (k : ℕ) :
    ‖(Lagrange.basis (Finset.range (L+1)) (equallySpacedNode s L) i).coeff k‖ ≤
      (2*Real.exp 1*(1+s)/s)^L := by
  let x := equallySpacedNode s L
  let A := (Finset.range (L+1)).erase i
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hm : i ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
  have hcard : A.card = L := by simp [A, Finset.card_erase_of_mem hm]
  have hx (j : ℕ) (hj : j ∈ A) : ‖x j‖ ≤ s := by
    have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    obtain ⟨h₀,h₁⟩ := equallySpacedNode_real_mem hs hL (show j ≤ L by omega)
    unfold x equallySpacedNode
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact h₁
  have hfac₁ : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hfac₂ : 0 < ((L-i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (L-i)
  have hfac₃ : 0 < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have hchoose : 0 < (L.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hchoose' : (L.choose i : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast Nat.choose_le_two_pow L i
  have hfac : (L.choose i : ℝ)* (i.factorial : ℝ)*((L-i).factorial : ℝ) = (L.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hB : ∏ j ∈ A, (1+‖x j‖) ≤ (1+s)^L := by
    calc
      _ ≤ ∏ _j ∈ A, (1+s) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun j hj => by linarith [hx j hj])
      _ = _ := by rw [Finset.prod_const, hcard]
  have hbase : Lagrange.basis (Finset.range (L+1)) x i =
      C (∏ j ∈ A, (x i-x j)⁻¹) * ∏ j ∈ A, (X-C (x j)) := by
    rw [Lagrange.basis, show (Finset.range (L+1)).erase i = A from rfl]
    simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hden : ‖∏ j ∈ A, (x i-x j)⁻¹‖ =
      ((s/(L : ℝ))^L*((i.factorial : ℝ)*((L-i).factorial : ℝ)))⁻¹ := by
    simp only [norm_prod, norm_inv, Finset.prod_inv_distrib]
    rw [show (∏ j ∈ A, ‖x i - x j‖) = _ from grid_dist_product hs hL hi]
  have hE : Real.exp L = (Real.exp 1)^L := by rw [← Real.exp_natCast_mul, mul_one]
  change ‖(Lagrange.basis (Finset.range (L+1)) x i).coeff k‖ ≤ _
  rw [hbase, coeff_C_mul, norm_mul, hden]
  calc
    _ ≤ ((s/(L : ℝ))^L*((i.factorial : ℝ)*((L-i).factorial : ℝ)))⁻¹*(1+s)^L :=
      mul_le_mul_of_nonneg_left ((norm_coeff_prod_linear_le A x k).trans hB) (by positivity)
    _ = ((1+s)/s)^L * ((L : ℝ)^L / (L.factorial : ℝ)) * (L.choose i : ℝ) := by
      rw [div_pow, div_pow, ← hfac]
      have hs' : s^L ≠ 0 := pow_ne_zero _ hs.ne'
      have hL' : (L : ℝ)^L ≠ 0 := pow_ne_zero _ hL₀.ne'
      field_simp
    _ ≤ ((1+s)/s)^L * Real.exp L * 2^L :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (L : ℝ) hL₀.le L)
        (by positivity)) hchoose' (by positivity) (by positivity)
    _ = _ := by rw [hE, mul_div_assoc, mul_assoc, mul_pow, mul_pow]; ring

theorem equallySpaced_coeff_le_of_eval_le {s : ℝ} (hs : 0 < s) {L : ℕ}
    (hL : 0 < L) (p : ℂ[X]) (hp : p.natDegree ≤ L) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ i : ℕ, i ≤ L → ‖p.eval (equallySpacedNode s L i)‖ ≤ B) (k : ℕ) :
    ‖p.coeff k‖ ≤ (4*Real.exp 1*(1+s)/s)^L * B := by
  let A := Finset.range (L+1)
  let x := equallySpacedNode s L
  have hx : Set.InjOn x A := (equallySpacedNode_injective hs hL).injOn
  have hD : p.degree < A.card := by
    have hd : p.degree ≤ (p.natDegree : WithBot ℕ) := p.degree_le_natDegree
    apply hd.trans_lt
    exact_mod_cast (show p.natDegree < A.card by simpa [A] using hp)
  have heq : p.coeff k =
      ∑ i ∈ A, p.eval (x i) * (Lagrange.basis A x i).coeff k := by
    conv_lhs => rw [Lagrange.eq_interpolate hx hD]
    rw [Lagrange.interpolate_apply]
    change (Polynomial.lcoeff ℂ k) (∑ i ∈ A, C (p.eval (x i)) * Lagrange.basis A x i) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul]
  have hN : ((L+1 : ℕ) : ℝ) ≤ 2^L := by exact_mod_cast
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L)))
  let K := 2*Real.exp 1*(1+s)/s
  have hK : 0 ≤ K := by unfold K; positivity
  rw [heq]
  calc
    _ ≤ ∑ i ∈ A, ‖p.eval (x i) * (Lagrange.basis A x i).coeff k‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ A, B*K^L := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ L := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul]
      exact mul_le_mul (he i hi') (equallySpaced_lagrange_coeff_le hs hL hi' k)
        (norm_nonneg _) hB
    _ = ((L+1 : ℕ) : ℝ)*(B*K^L) := by simp [A, nsmul_eq_mul]
    _ ≤ 2^L * (B*K^L) := mul_le_mul_of_nonneg_right hN (mul_nonneg hB (pow_nonneg hK _))
    _ = _ := by
      rw [show 4*Real.exp 1*(1+s)/s = 2*K by unfold K; ring, mul_pow]
      ring

end Paper

