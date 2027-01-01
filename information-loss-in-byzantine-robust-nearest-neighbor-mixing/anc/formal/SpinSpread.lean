import NuclearSpread
import SpinGroups
open Matrix Finset
noncomputable section
namespace NNM

open Group4
variable {ι : Type} [DecidableEq ι]

theorem spin_spread (P : ℕ) (hp : 0 < P) (U' H : Finset ι)
    (dis : ∀ i ∈ H, i ∉ U') (ph : 1 < (H.card:ℝ))
    (g : ι → Group4) (r : ι → ℝ) (a s : ℝ)
    (small : (H.filter fun i => g i ≠ A1).card ≤ 2*U'.card)
    (ha : 0 < a) (ub : a ≤ 1) (bal : (H.card:ℝ)*a = U'.card*(42/100:ℝ))
    (cl : ∀ i, g i=A1 → chordSq (r i) (seed4 A1) < (a/100)^2) :
    let X := doubleX P U' (spinAt ∘ r) a (42/100) s
    totalPair H X ≤ 5*((H.card:ℝ)-1)*U'.card ∧ totalVar H X ≤ 9*U'.card := by
  intro X
  let Z := twin P (spinAt (seed4 A1)) (s*a) (42/100-a)
  let d i := nuclear (X i-Z)
  have bound (i : ι) (hi : i ∈ H) :
      d i ≤ a/100 + if g i ≠ A1 then 102/100 else 0 := by
    unfold d X Z doubleX
    rw [twin_nuclear _ hp]
    simp only [sig,dis i hi,ite_false,sub_zero,sub_self,abs_zero,add_zero,zero_mul,
      Function.comp_apply,spinAt,spin_diff,spin_norm]
    change 51/100 * Real.sqrt (chordSq (r i) (seed4 A1)) ≤ _
    split
    · have v : Real.sqrt (chordSq (r i) (seed4 A1)) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [chord_max (r i) (seed4 A1)]⟩
      linarith
    · rename_i h
      have v := Real.sqrt_le_sqrt (cl i (not_not.mp h)).le
      rw [Real.sqrt_sq (by positivity : 0 ≤ a/100)] at v
      linarith
  have cnt : ((H.filter fun i => g i ≠ A1).card : ℝ) ≤ 2*U'.card := by exact_mod_cast small
  have b : ∑ i ∈ H, d i ≤ 205/100*U'.card := by
    have u := sum_le_sum bound
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
    linarith [Nat.cast_nonneg (α:=ℝ) U'.card]
  have e : ∑ i ∈ H, d i^2 ≤ 103/100*∑ i ∈ H, d i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have v := bound i hi
    have q : 0 ≤ d i := nuclear_nn _
    split at v <;> nlinarith
  constructor
  · apply (pair_spread H X Z).trans
    change 2*((H.card:ℝ)-1)*(∑ i ∈ H, d i) ≤ _
    have pos := sub_pos.mpr ph
    nlinarith [mul_le_mul_of_nonneg_left b pos.le,
      mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) U'.card)]
  · apply (var_spread H X Z (by linarith)).trans
    change 4*(∑ i ∈ H, d i^2) ≤ _
    linarith [Nat.cast_nonneg (α:=ℝ) U'.card]
end NNM
