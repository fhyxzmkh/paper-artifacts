import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


open Finset
noncomputable section
namespace NNM
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (S : Finset ι) (x : ι → E) : E := (S.card : ℝ)⁻¹ • ∑ i ∈ S, x i
def Near (x : ι → E) (i : ι) (S : Finset ι) : Prop :=
  ∀ j ∈ S, ∀ k, k ∉ S → ‖x j - x i‖ ≤ ‖x k - x i‖

lemma scaled_avg (S : Finset ι) (x : ι → E) (p : 0 < (S.card : ℝ)) :
    (S.card : ℝ) • avg S x = ∑ i ∈ S, x i := by
  unfold avg
  rw [smul_smul, mul_inv_cancel₀ p.ne', one_smul]

lemma avg_bound (S : Finset ι) (x : ι → E) (y : E) (p : 0 < (S.card : ℝ)) :
    (S.card : ℝ) * ‖avg S x - y‖ ≤ ∑ i ∈ S, ‖x i - y‖ := by
  have u := norm_sum_le S (fun i => x i - y)
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← scaled_avg S x p,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos p] at u
  exact u

lemma cs (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

lemma compare_sums (S T : Finset ι) (c : S.card ≤ T.card) (x : ι → ℝ)
    (ord : ∀ j ∈ S, ∀ k, k ∉ S → x j ≤ x k) :
    (T.card : ℝ) * ∑ i ∈ S, x i ≤ (S.card : ℝ) * ∑ i ∈ T, x i := by
  classical
  by_cases hh : S.Nonempty
  · obtain ⟨j,hj,hm⟩ := S.exists_max_image x hh
    have u : (∑ i ∈ S, x i) ≤ (S.card : ℝ) * x j := by
      simpa using sum_le_card_nsmul S x (x j) hm
    have v : (∑ i ∈ S \ T, x i) ≤ ((S \ T).card : ℝ) * x j := by
      simpa using sum_le_card_nsmul (S \ T) x (x j) (fun i hi => hm i (mem_sdiff.mp hi).1)
    have w : ((T \ S).card : ℝ) * x j ≤ ∑ i ∈ T \ S, x i := by
      simpa using (sum_le_sum (s := T \ S) (fun i hi => ord j hj i (mem_sdiff.mp hi).2))
    have eq := card_sdiff_add_card_inter S T
    have eq' := card_sdiff_add_card_inter T S
    rw [inter_comm] at eq'
    have diff : ((T \ S).card : ℝ) - (S \ T).card = (T.card : ℝ) - S.card := by
      have e : (T \ S).card + S.card = (S \ T).card + T.card := by omega
      have e' : ((T \ S).card : ℝ) + S.card = ((S \ T).card : ℝ) + T.card := by exact_mod_cast e
      linarith
    have low : ((T.card : ℝ) - S.card) * x j ≤ (∑ i ∈ T, x i) - ∑ i ∈ S, x i := by
      rw [← diff, sub_mul, ← sum_sdiff_sub_sum_sdiff]
      exact sub_le_sub w v
    have c' : (S.card : ℝ) ≤ T.card := by exact_mod_cast c
    nlinarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr c'),
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) S.card)]
  · simp [not_nonempty_iff_eq_empty.mp hh]

lemma centered (H : Finset ι) (x : ι → E) (p : 0 < (H.card : ℝ)) :
    ∑ i ∈ H, (x i - avg H x) = 0 := by
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, scaled_avg H x p, sub_self]
end NNM
