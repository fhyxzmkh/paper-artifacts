import PartialUpper
import Mathlib.Algebra.Group.Fin.Basic
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I S : Type} [Fintype I] [Fintype S] {k d : ℕ}


theorem ordered {T : Type} [Fintype T] (f : T → ℝ) (hf : Function.Injective f)
    (h : Fintype.card T = d) : ∃ p : T ≃ Fin d, ∀ i j, p i < p j ↔ f i < f j := by
  let U := univ.image f
  have hu : U.card = d := (card_image_of_injective univ hf).trans (card_univ.trans h)
  let g := fun i => (⟨f i,mem_image_of_mem f (mem_univ i)⟩ : U)
  let e := U.orderIsoOfFin hu
  have hi : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hp := (Fintype.bijective_iff_injective_and_card (fun i => e.symm (g i))).mpr
    ⟨e.symm.injective.comp hi,by simp [h]⟩
  exact ⟨Equiv.ofBijective _ hp,fun _ _ => e.symm.lt_iff_lt⟩

theorem cut_sub (i v : Fin d) :
    (i-v).val = if i < v then d - v.val + i.val else i.val-v.val := by
  split
  · next h =>
      rw [Fin.val_sub,Nat.mod_eq_of_lt]
      omega
  · next h => exact Fin.sub_val_of_le (le_of_not_gt h)

theorem shift_cmp {T : Type} (f : T → ℝ) (a : T ≃ Fin d)
    (ha : ∀ i j, a i < a j ↔ f i < f j) (i j v : T) :
    (if a i - a v < a j - a v then (1:ℝ) else if a j - a v < a i - a v then -1 else 0)
      = cutCmp f v i j := by
  simp only [cutCmp,cmp,← ha]
  simp only [Fin.lt_def]
  rw [cut_sub,cut_sub]
  split_ifs <;> first | omega | norm_num

def strictList (p : Fin k → ℝ) (d : ℕ) (u : ℝ) :=
  (∀ i : Fin k, i.val < d → p i ≠ u) ∧
  ∀ i j : Fin k, i.val < d → j.val < d → p i = p j → i = j

def flag (p : Fin k → ℝ) (u : ℝ) (t : Fin k) : ℚ :=
  if p t < u then -1 else if u < p t then 1 else 0

def τ (p : Fin k → ℝ) (u : ℝ) (t : Fin k) : ℝ := (p t - u)⁻¹

def localSign (p : Fin k → ℝ) (u : ℝ) (i j : Fin k) :=
  level p i j - (flag p u i - flag p u j)

theorem local_cmp (p : Fin k → ℝ) (u : ℝ) (i j : Fin k)
    (hi : p i ≠ u) (hj : p j ≠ u) :
    (localSign p u i j : ℝ) = cmp (τ p u) i j := by
  rcases lt_or_gt_of_ne hi with h|h <;> rcases lt_or_gt_of_ne hj with g|g
  · have he (i j : Fin k) (h : p i < u) (g : p j < u) :
        τ p u i < τ p u j ↔ p j < p i := by
      simp only [τ,inv_lt_inv_of_neg (sub_neg.mpr h) (sub_neg.mpr g),sub_lt_sub_iff_right]
    simp [localSign,level,flag,h,g,cmp,he i j h g,he j i g h]
    split_ifs <;> norm_num
  · have hh : τ p u i < τ p u j := lt_trans (inv_lt_zero.mpr (sub_neg.mpr h)) (inv_pos.mpr (sub_pos.mpr g))
    norm_num [cmp,localSign,level,flag,hh,hh.not_gt,h,g,g.not_gt,h.trans g,(h.trans g).not_gt]
  · have hh : τ p u j < τ p u i := lt_trans (inv_lt_zero.mpr (sub_neg.mpr g)) (inv_pos.mpr (sub_pos.mpr h))
    norm_num [cmp,localSign,level,flag,hh,hh.not_gt,h,g,h.not_gt,g.trans h]
  · have he (i j : Fin k) (h : u < p i) (g : u < p j) :
        τ p u i < τ p u j ↔ p j < p i := by
      simp only [τ,inv_lt_inv₀ (sub_pos.mpr h) (sub_pos.mpr g),sub_lt_sub_iff_right]
    simp [localSign,level,flag,h,g,h.not_gt,g.not_gt,cmp,he i j h g,he j i g h]
    split_ifs <;> norm_num

theorem local_missing (p : Fin k → ℝ) (u : ℝ) (i j : Fin k)
    (h : p i = u ∨ p j = u) : localSign p u i j = 0 := by
  rcases h with h|h
  · rcases lt_trichotomy (p j) u with g|g|g <;> simp_all [localSign,level,flag]; split_ifs <;> linarith
  · simp [localSign,level,flag,h];split_ifs <;> linarith

def internalTable (σ : I → Perm k) (p : Fin k → ℝ) (u : ℝ) (e : Pair k) (i : I) :=
  localSign p u (σ i (left e)) (σ i (right e))

theorem internalTable_free (σ : I → Perm k) (group : I → S) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (v : Vec I) (hv : table (countsBy σ d group) v = 0) :
    table (baseline σ p) v = table (internalTable σ p u) v := by
  have hs (j) : ∑ i, (flag p u (σ i j):ℝ)*v i = 0 := by
    apply fixed_scores σ group hv j (fun t => (flag p u t:ℝ)) 0
    intro t ht
    simp [flag,hp t ht]
  ext e
  rw [table_apply,table_apply]
  unfold internalTable localSign baseline
  push_cast
  simp only [sub_mul,sum_sub_distrib,hs,sub_zero]

#print axioms shift_cmp
#print axioms local_cmp
#print axioms internalTable_free
end Wd
end Certificate