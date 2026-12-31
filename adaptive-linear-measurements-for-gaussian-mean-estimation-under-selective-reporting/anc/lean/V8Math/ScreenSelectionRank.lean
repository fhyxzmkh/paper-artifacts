import V8Math.OrderLp
import V8Math.PivotRankAverage

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.Ranks
noncomputable section

theorem average_selected_sum {N : ℕ} {u : Reports N} (hu : Function.Injective u)
    (k : ℕ) (q : ℝ → ℝ) :
    average k q u = (∑ j, if preceding u j < k then q (u j) else 0)/(k:ℝ) := by
  unfold average total
  rw [← Equiv.sum_comp (Tuple.sort u) (fun j => if preceding u j < k then q (u j) else 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [preceding_order hu,entry,order,ite_mul,one_mul,zero_mul]

theorem total_below_threshold {N : ℕ} (u : Reports N) (x : ℝ) (q : ℝ → ℝ) :
    total (below u x) q u = belowProfileSum q x u := by
  unfold total belowProfileSum
  rw [← Equiv.sum_comp (Tuple.sort u) (fun j => if u j < x then q (u j) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  change entry (below u x) j*q (order j u) = if order j u < x then q (order j u) else 0
  simp only [order_lt]
  simp only [entry,ite_mul,one_mul,zero_mul]

theorem selected_iff_drop_pivot {n : ℕ} (r : Fin (n+1)) (i : Fin (n+2)) (u : Reports (n+2)) :
    preceding u i < r.val+1 ↔ u i ≤ order r (fun j => u (i.succAbove j)) := by
  rw [split_rank,← not_lt,order_lt]
  omega

theorem average_drop_selected {n : ℕ} (r : Fin (n+1)) (i : Fin (n+2))
    {u : Reports (n+2)} (hu : Function.Injective u)
    (hi : preceding u i < r.val+1) (f : ℝ → ℝ) :
    average (r.val+1) f u =
      (f (u i)+total r.val f (fun j => u (i.succAbove j)))/((r.val+1:ℕ):ℝ) := by
  let v : Reports (n+1) := fun j => u (i.succAbove j)
  let t := order r v
  have hinj : Function.Injective v := hu.comp Fin.succAbove_right_injective
  have ht : u i < t := by
    have h := (selected_iff_drop_pivot r i u).mp hi
    apply lt_of_le_of_ne h
    intro he
    have hh := hu he
    exact (Fin.succAbove_ne i (Tuple.sort v r)) hh.symm
  have hbefore : below v t = r.val := preceding_order hinj r
  have hU : below u t = r.val+1 := by
    unfold below
    rw [Fin.sum_univ_succAbove _ i,ite_eq_left ht]
    change 1+below v t = r.val+1
    omega
  unfold average
  congr 1
  rw [← hU,total_below_threshold,← hbefore,total_below_threshold]
  unfold belowProfileSum
  rw [Fin.sum_univ_succAbove _ i,ite_eq_left ht]

end
end V8.RealModel.Ranks
