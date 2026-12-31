import V8Math.UniformMoments
import Mathlib.Data.Fin.Tuple.Sort

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def order (i : Fin n) (y : Reports n) := y (Tuple.sort y i)
def below (y : Reports n) (a : ℝ) : ℕ := ∑ j, if y j < a then 1 else 0
def preceding (y : Reports n) (j : Fin n) := below y (y j)

theorem order_mono (y : Reports n) : Monotone (fun i => order i y) :=
  Tuple.monotone_sort y

theorem below_meas {X : Type} [MeasurableSpace X] {Y : X → Reports n} {f : X → ℝ}
    (mY : Measurable Y) (mf : Measurable f) : Measurable (fun x => below (Y x) (f x)) :=
  Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_lt ((measurable_pi_apply j).comp mY) mf) measurable_const measurable_const

theorem order_lt (i : Fin n) (y : Reports n) (a : ℝ) :
    order i y < a ↔ i.val < below y a := by
  have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone
    (j := i) (a := a) (Tuple.monotone_sort y)
  rw [Finset.card_filter] at h
  have he := Equiv.sum_comp (Tuple.sort y) (fun j => if y j < a then (1:ℕ) else 0)
  simp only [Function.comp_apply] at h
  rw [order,← h,below,← he]

theorem order_meas (i : Fin n) : Measurable (order i) := by
  apply measurable_of_Iio
  intro a
  have h : order i ⁻¹' Iio a = {y | i.val < below y a} := Set.ext fun y => order_lt i y a
  rw [h]
  exact measurableSet_lt measurable_const
    (below_meas (show Measurable (fun y : Reports n => y) from measurable_id) measurable_const)

theorem order_strict {y : Reports n} (hy : Function.Injective y) :
    StrictMono (fun i => order i y) :=
  (order_mono y).strictMono_of_injective (hy.comp (Tuple.sort y).injective)

theorem preceding_order {y : Reports n} (hy : Function.Injective y) (i : Fin n) :
    preceding y (Tuple.sort y i) = i.val := by
  unfold preceding below
  rw [← Equiv.sum_comp (Tuple.sort y) (fun j => if y j < y (Tuple.sort y i) then (1:ℕ) else 0)]
  have e (j : Fin n) : y (Tuple.sort y j) < y (Tuple.sort y i) ↔ j < i :=
    (order_strict hy).lt_iff_lt
  simp_rw [e]
  rw [← Finset.card_filter,show Finset.univ.filter (fun j => j < i) = Finset.Iio i by ext;simp,
    Fin.card_Iio]

theorem order_read {y : Reports n} (hy : Function.Injective y) (i : Fin n) (f : ℝ → ℝ) :
    f (order i y) = ∑ j, if preceding y j = i.val then f (y j) else 0 := by
  rw [← Equiv.sum_comp (Tuple.sort y) (fun j => if preceding y j = i.val then f (y j) else 0)]
  simp only [preceding_order hy,Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Ranks

end
end V8.RealModel
