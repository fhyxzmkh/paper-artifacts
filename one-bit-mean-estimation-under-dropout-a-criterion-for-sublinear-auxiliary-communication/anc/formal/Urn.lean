import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Vandermonde
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

/-- A shifted Vandermonde sum includes only part of the target diagonal. -/
theorem partial_diagonal (a b s d : ℕ) :
    (∑ ij ∈ antidiagonal s, (a+d).choose (ij.1+d)*b.choose ij.2) ≤
       ((a+b)+d).choose (s+d) := by
  let e : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun x => (x.1+d,x.2),by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    simp at h
    simp [h.1,h.2]⟩
  have hs : (antidiagonal s).map e ⊆ antidiagonal (s+d) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    have hh := mem_antidiagonal.mp hi
    rw [mem_antidiagonal]
    change i.1+d+i.2=s+d
    omega
  rw [show a+b+d=a+d+b by omega,Nat.add_choose_eq]
  have h := sum_le_sum_of_subset hs (f:=fun ij => (a+d).choose ij.1*b.choose ij.2)
  rw [sum_map] at h
  exact h

def urnWeight (a b s : ℕ) (ij : ℕ × ℕ) :=
   ((a.choose ij.1 : ℝ) * b.choose ij.2) / ((a+b).choose s : ℝ)

theorem urn_total (a b s : ℕ) (h : s ≤ a+b) :
    ∑ ij ∈ antidiagonal s, urnWeight a b s ij = 1 := by
  have hc : 0 < ((a+b).choose s:ℝ) := by exact_mod_cast Nat.choose_pos h
  have he : (∑ ij ∈ antidiagonal s, (a.choose ij.1 : ℝ)*b.choose ij.2) =
      ((a+b).choose s:ℝ) := by exact_mod_cast (Nat.add_choose_eq a b s).symm
  unfold urnWeight
  simp only [div_eq_mul_inv,← sum_mul]
  rw [he,mul_inv_cancel₀ hc.ne']

theorem shifted_one (a m : ℕ) :
    ((a+1).choose (m+1) : ℝ)*((m:ℝ)+1) = ((a:ℝ)+1)*a.choose m := by
  exact_mod_cast (Nat.add_one_mul_choose_eq a m).symm

theorem shifted_two (a m : ℕ) :
    ((a+2).choose (m+2) : ℝ)*((m:ℝ)+1)*(m+2) =
        ((a:ℝ)+1)*(a+2)*a.choose m := by
  have h := shifted_one (a+1) (m+1)
  simp only [Nat.cast_add_one,show (a:ℝ)+1+1=a+2 by ring,
    show (m:ℝ)+1+1=m+2 by ring] at h
  rw [mul_right_comm,h]
  linarith [congrArg (fun x : ℝ => x*((a:ℝ)+2)) (shifted_one a m)]

theorem urn_inverse_one (a b s : ℕ) (h : s ≤ a+b) :
    (∑ ij ∈ antidiagonal s, urnWeight a b s ij / ((ij.1:ℝ)+1)) ≤
    (((a+b:ℕ):ℝ)+1)/(((s:ℝ)+1)*(a+1)) := by
  have hc : 0 < ((a+b).choose s:ℝ) := by exact_mod_cast Nat.choose_pos h
  have ha : 0 < (a:ℝ)+1 := by positivity
  have hk := shifted_one (a+b) s
  let N := (((a+b).choose s:ℝ))*((a:ℝ)+1)
  have hn : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_right _ hn
  rw [sum_mul]
  have hx (ij : ℕ × ℕ) : urnWeight a b s ij / ((ij.1:ℝ)+1) * N =
      ((a+1).choose (ij.1+1):ℝ)*b.choose ij.2 := by
    unfold urnWeight N
    have hv := shifted_one a ij.1
    rw [← eq_div_iff (by positivity : (ij.1:ℝ)+1 ≠ 0)] at hv
    rw [hv]
    field_simp
  rw [sum_congr rfl (fun ij _ => hx ij)]
  refine (show _ ≤ ((a+b+1).choose (s+1):ℝ) from by
    exact_mod_cast partial_diagonal a b s 1).trans (le_of_eq ?_)
  unfold N
  rw [← eq_div_iff (by positivity : (s:ℝ)+1 ≠ 0)] at hk
  rw [hk]
  field_simp

theorem urn_inverse_two (a b s : ℕ) (h : s ≤ a+b) :
    (∑ ij ∈ antidiagonal s, urnWeight a b s ij / (((ij.1:ℝ)+1)*(ij.1+2))) ≤
    ((((a+b:ℕ):ℝ)+1)*(((a+b:ℕ):ℝ)+2))/(((s:ℝ)+1)*(s+2)*(a+1)*(a+2)) := by
  have hc : 0 < ((a+b).choose s:ℝ) := by exact_mod_cast Nat.choose_pos h
  have hk := shifted_two (a+b) s
  let N := (((a+b).choose s:ℝ))*((a:ℝ)+1)*(a+2)
  have hn : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_right _ hn
  rw [sum_mul]
  have hx (ij : ℕ × ℕ) : urnWeight a b s ij / (((ij.1:ℝ)+1)*(ij.1+2)) * N =
      ((a+2).choose (ij.1+2):ℝ)*b.choose ij.2 := by
    unfold urnWeight N
    have hv := shifted_two a ij.1
    rw [mul_assoc,← eq_div_iff (by positivity : ((ij.1:ℝ)+1)*(ij.1+2) ≠ 0)] at hv
    rw [hv]
    field_simp
  rw [sum_congr rfl (fun ij _ => hx ij)]
  refine (show _ ≤ ((a+b+2).choose (s+2):ℝ) from by
    exact_mod_cast partial_diagonal a b s 2).trans (le_of_eq ?_)
  unfold N
  rw [mul_assoc,← eq_div_iff (by positivity : ((s:ℝ)+1)*(s+2) ≠ 0)] at hk
  rw [hk]
  field_simp
end Dropout

#print axioms Dropout.partial_diagonal
#print axioms Dropout.urn_total
#print axioms Dropout.shifted_one
#print axioms Dropout.shifted_two
#print axioms Dropout.urn_inverse_one
#print axioms Dropout.urn_inverse_two
