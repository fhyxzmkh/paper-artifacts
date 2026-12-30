import Paper.LatticePackedConvolution
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

def roundedCyclicConvolution (Q : ℕ) (a b : ZMod N → ℕ) (i : ZMod N) : ℕ :=
  cyclicConvolution a b i / Q

theorem roundedCyclicConvolution_le {Q : ℕ} (hQ : 0 < Q)
    {a b : ZMod N → ℕ} {p r : ZMod N → ℝ}
    (ha : ∀ i, (a i : ℝ) / Q ≤ p i) (hb : ∀ i, (b i : ℝ) / Q ≤ r i)
    (i : ZMod N) : (roundedCyclicConvolution Q a b i : ℝ) / Q ≤ cyclicConvolution p r i := by
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hfloor : (roundedCyclicConvolution Q a b i : ℝ) * Q ≤ cyclicConvolution a b i := by
    exact_mod_cast Nat.div_mul_le_self (cyclicConvolution a b i) Q
  apply ((div_le_div_iff_of_pos_right hQR).2 ((le_div_iff₀ hQR).2 hfloor)).trans
  simp only [cyclicConvolution, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_div, ← div_mul_div_comm]
  exact mul_le_mul (ha j) (hb (i-j)) (by positivity) ((by positivity : (0 : ℝ) ≤ (a j : ℝ)/Q).trans (ha j))

theorem roundedCyclicConvolution_missing_mass {Q : ℕ} (hQ : 0 < Q)
    {a b : ZMod N → ℕ} (ha : ∑ i, a i ≤ Q) (hb : ∑ i, b i ≤ Q) :
    1 - (∑ i, (roundedCyclicConvolution Q a b i : ℝ)/Q) ≤
      (1 - ∑ i, (a i : ℝ)/Q) + (1 - ∑ i, (b i : ℝ)/Q) + (N : ℝ)/Q := by
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hfloor (i : ZMod N) : ((cyclicConvolution a b i : ℕ) : ℝ) / Q / Q -
      (roundedCyclicConvolution Q a b i : ℝ) / Q ≤ 1 / Q := by
    rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hQR).2
    apply (sub_le_iff_le_add).2
    refine (div_le_iff₀ hQR).2 ?_
    rw [add_mul, one_mul]
    have h := Nat.mod_add_div (cyclicConvolution a b i) Q
    have hm := Nat.mod_lt (cyclicConvolution a b i) hQ
    have h' : cyclicConvolution a b i ≤ roundedCyclicConvolution Q a b i * Q + Q := by
      rw [roundedCyclicConvolution, Nat.mul_comm (_ / Q) Q]
      omega
    exact_mod_cast (by simpa only [Nat.add_comm Q] using h' :
      cyclicConvolution a b i ≤ Q + roundedCyclicConvolution Q a b i * Q)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfloor i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one] at hsum
  have hMass := sum_cyclicConvolution a b
  have hc : (∑ i, ((cyclicConvolution a b i : ℕ) : ℝ)) =
      (∑ i, (a i : ℝ)) * ∑ i, (b i : ℝ) := by exact_mod_cast hMass
  rw [hc, div_div, ← div_mul_div_comm] at hsum
  have hA : (∑ i, (a i : ℝ))/Q ≤ 1 := (div_le_one hQR).2 (by exact_mod_cast ha)
  have hB : (∑ i, (b i : ℝ))/Q ≤ 1 := (div_le_one hQR).2 (by exact_mod_cast hb)
  simp only [← Finset.sum_div]
  nlinarith only [hsum, mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)]

theorem acceptance_rounding_error {Q : ℕ} {a : ZMod N → ℕ} {p f : ZMod N → ℝ}
    (ha : ∀ i, (a i : ℝ) / Q ≤ p i) (hp : ∑ i, p i = 1)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i, (a i : ℝ)/Q * f i) ≤ (∑ i, p i * f i) ∧
      (∑ i, p i * f i) - (∑ i, (a i : ℝ)/Q * f i) ≤ 1 - ∑ i, (a i : ℝ)/Q := by
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hf i).1
  · rw [← Finset.sum_sub_distrib, ← hp, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_left (hf i).2 (sub_nonneg.2 (ha i))).trans_eq (mul_one _)

end Paper
