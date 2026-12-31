import V8Math.TwoPivotRank
import V8Math.OrderLipschitz

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.Ranks
noncomputable section

variable {n : ℕ}

theorem total_at_rank {u : Reports n} (hu : Function.Injective u) (r : Fin n) (f : ℝ → ℝ) :
    total (r.val+1) f u = f (order r u) + ∑ j, if u j < order r u then f (u j) else 0 := by
  have he :
      (∑ j, if u j < order r u then f (u j) else 0) =
        ∑ j : Fin n, if j < r then f (order j u) else 0 := by
    rw [← Equiv.sum_comp (Tuple.sort u) (fun j => if u j < order r u then f (u j) else 0)]
    exact Finset.sum_congr rfl fun i _ => by
      change (if order i u < order r u then f (order i u) else 0) = _
      simp only [(order_strict hu).lt_iff_lt]
  have hsingle : (∑ j : Fin n, if j = r then f (order j u) else 0) = f (order r u) := by simp
  rw [he,total,← hsingle,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = r
  · subst j
    simp [entry]
  · by_cases hk : j < r
    · simp [entry,hj,hk,show j.val < r.val+1 by omega]
    · have h : ¬j.val < r.val+1 := by
        intro hc
        have hr : r.val ≤ j.val := le_of_not_gt hk
        apply hj
        exact Fin.ext (by omega)
      simp [entry,hj,hk,h]

theorem coordinate_eq_order_of_preceding {u : Reports n} (hu : Function.Injective u)
    (r i : Fin n) (hi : preceding u i = r.val) : u i = order r u := by
  let j := (Tuple.sort u).symm i
  have hj : Tuple.sort u j = i := (Tuple.sort u).apply_symm_apply _
  have hEq := preceding_order hu j
  have he : order j u = u i := by rw [order,hj]
  rw [hj,hi] at hEq
  have hJ : j = r := Fin.ext hEq.symm
  exact (hJ ▸ he).symm

def belowProfileSum {n : ℕ} (f : ℝ → ℝ) (x : ℝ) (u : Reports n) :=
  ∑ i, if u i < x then f (u i) else 0

def aboveMirrorProfileSum {n : ℕ} (g : ℝ → ℝ) (y : ℝ) (u : Reports n) :=
  ∑ i, if y < u i then g (1-u i) else 0

theorem two_pivot_rank_totals (r : Fin (n+2)) (hrs : r < r.rev)
    {u : Reports (n+2)} (hu : Function.Injective u) {i : Fin (n+2)} {j : Fin (n+1)}
    (hi : preceding u i = r.val) (hj : preceding u (i.succAbove j) = r.rev.val)
    (f g : ℝ → ℝ) :
    let x := u i
    let y := u (i.succAbove j)
    let z : Reports n := fun l => u (i.succAbove (j.succAbove l))
    total (r.val+1) f u = f x+belowProfileSum f x z ∧
      total (r.val+1) g (mirror u) = g (1-y)+aboveMirrorProfileSum g y z := by
  let x := u i
  let y := u (i.succAbove j)
  let v : Reports (n+1) := fun t => u (i.succAbove t)
  let w : Reports n := fun t => v (j.succAbove t)
  have hx : order r u = x := (coordinate_eq_order_of_preceding hu _ _ hi).symm
  have hy : order r.rev u = y := (coordinate_eq_order_of_preceding hu _ _ hj).symm
  have hxy : x < y := by rw [← hx,← hy]; exact order_strict hu hrs
  have hm : Function.Injective (mirror u) := by
    intro a b hab
    apply hu
    change 1-u a = 1-u b at hab
    linarith
  change total (r.val+1) f u = f x+belowProfileSum f x w ∧
    total (r.val+1) g (mirror u) = g (1-y)+aboveMirrorProfileSum g y w
  constructor
  · rw [total_at_rank hu,hx,Fin.sum_univ_succAbove _ i]
    change f x + ((if x < x then f x else 0)+
      ∑ t : Fin (n+1), if v t < x then f (v t) else 0) = _
    rw [Fin.sum_univ_succAbove _ j]
    simp only [lt_irrefl,ite_false,ite_eq_right hxy.not_gt,zero_add,belowProfileSum,y,v,w]
  · rw [total_at_rank hm,mirror_order_rev,hy]
    have hp (i' : Fin (n+2)) :
        (if mirror u i' < 1-y then g (mirror u i') else 0) =
          if y < u i' then g (1-u i') else 0 := by simp [mirror,sub_lt_sub_iff_left]
    simp_rw [hp]
    rw [Fin.sum_univ_succAbove _ i]
    change g (1-y) + ((if y < x then g (1-x) else 0)+
      ∑ t : Fin (n+1), if y < v t then g (1-v t) else 0) = _
    rw [Fin.sum_univ_succAbove _ j]
    simp only [ite_eq_right hxy.not_gt,lt_irrefl,ite_false,zero_add,aboveMirrorProfileSum,y,v,w]

end
end V8.RealModel.Ranks
