import WidthLimit
import Threshold
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {k n : ℕ} {E : Type} [Fintype E]


def vecOrder (l r : E → Fin k) (p : Perm k) : Vec E :=
  fun e => projected p (l e) (r e)

omit [Fintype E] in
theorem rev_vec (l r : E → Fin k) (p : Perm k) :
    vecOrder l r (p.trans Fin.revPerm) = -vecOrder l r p := by
  ext e
  let i := l e
  let j := r e
  have ho : order (p.trans Fin.revPerm) i j = order p j i := by
    simp only [order,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev]
  change projected _ i j = -projected p i j
  rw [← projected_anti p j i,projected,projected,ho]
  simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
  rw [Nat.cast_sub (show (p i).val + 1 ≤ k from (p i).isLt),
    Nat.cast_sub (show (p j).val + 1 ≤ k from (p j).isLt)]
  push_cast;ring

def maxOrder (idx : E ≃ Fin n) (l r : E → Fin k) (x : Cube n) : ℝ :=
  univ.sup' univ_nonempty (fun p : Perm k =>
    pairing (ratVec (signs idx x)) (vecOrder l r p))

theorem best (idx : E ≃ Fin n) (l r : E → Fin k) (x : Cube n) :
    ∃ p : Perm k, maxOrder idx l r x = pairing (ratVec (signs idx x)) (vecOrder l r p) := by
  obtain ⟨p,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun p : Perm k =>
    pairing (ratVec (signs idx x)) (vecOrder l r p))
  exact ⟨p,h⟩

theorem order_abs_le (idx : E ≃ Fin n) (l r : E → Fin k) (x : Cube n) (p : Perm k) :
    |pairing (ratVec (signs idx x)) (vecOrder l r p)| ≤ maxOrder idx l r x := by
  have h (q : Perm k) : pairing (ratVec (signs idx x)) (vecOrder l r q) ≤ maxOrder idx l r x :=
    le_sup' (f := fun u => pairing (ratVec (signs idx x)) (vecOrder l r u)) (mem_univ q)
  have ht := h (p.trans Fin.revPerm)
  rw [rev_vec,map_neg] at ht
  exact abs_le.mpr ⟨by linarith,h p⟩

theorem max_order_tight (idx : E ≃ Fin n) (l r : E → Fin k) (x : Cube n) :
    ∃ z : Vec E, (∀ e, |z e| ≤ 1) ∧ maxOrder idx l r x = pairing (ratVec (signs idx x)) z ∧
      ∀ y, pairing (ratVec (signs idx y)) z ≤ maxOrder idx l r y := by
  obtain ⟨p,h⟩ := best idx l r x
  exact ⟨vecOrder l r p,fun e => projected_abs _ _ _,h,
    fun y => (le_abs_self _).trans (order_abs_le idx l r y p)⟩

theorem projected_order_expectation {b : ℝ} (hb : Real.sqrt (Real.pi/2) < b) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {E : Type} [Fintype E] (idx : E ≃ Fin n)
      {l r : E → Fin k}, Simple l r →
      (𝔼 x, maxOrder idx l r x) ≤ b*(k*Real.sqrt k) := by
  filter_upwards [projection_width hb] with k h
  intro n T _ idx l r hs
  apply h idx hs
  intro x
  obtain ⟨p,hp⟩ := best idx l r x
  refine ⟨p,le_of_eq ?_⟩
  rw [hp,pair_eq]
  apply Fintype.sum_equiv idx
  intro e
  simp [ratVec,signs,vecOrder,signBit,widths]
  split <;> simp

#print axioms projected_order_expectation

end Wd
end Certificate