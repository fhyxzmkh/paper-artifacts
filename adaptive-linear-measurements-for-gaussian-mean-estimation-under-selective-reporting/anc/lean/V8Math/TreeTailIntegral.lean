import V8Math.OrderCoupling

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ}

/-- Descending order statistics, with ties counted with multiplicity. -/
def upperOrder (i : Fin n) (y : Reports n) : ℝ := -order i (fun j => -y j)

def upperCount (y : Reports n) (x : ℝ) : ℕ := below (fun i => -y i) (-x)

theorem upperCount_eq (y : Reports n) (x : ℝ) :
    upperCount y x = ∑ i, if x < y i then 1 else 0 := by
  simp only [upperCount,below,neg_lt_neg_iff]

theorem upperCount_le (y : Reports n) (x : ℝ) : upperCount y x ≤ n := by
  rw [upperCount_eq]
  exact hits_bound (fun i (_ : Unit) => y i) x ()

theorem upperOrder_exceeds (i : Fin n) (y : Reports n) (x : ℝ) :
    x < upperOrder i y ↔ i.val < upperCount y x := by
  rw [upperCount,← order_lt i]
  unfold upperOrder
  constructor <;> intro h <;> linarith only [h]

private theorem entry_count {k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, entry k i) = (k:ℝ) := by
  by_cases h0 : k = 0
  · simp [h0,entry]
  have hp : 0 < k := Nat.pos_of_ne_zero h0
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp.trans_le hk
  have hc : Cut n k ((k:ℝ)/n) := ⟨hp,hk,by field_simp⟩
  exact hc.entries

theorem cappedCount_eq_sum (y : Reports n) (k : ℕ) (x : ℝ) :
    min (k:ℝ) (upperCount y x) =
      ∑ i : Fin n, entry k i * (Iio (upperOrder i y)).indicator (fun _ => (1:ℝ)) x := by
  rw [← Nat.cast_min,← entry_count ((min_le_right _ _).trans (upperCount_le y x))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hk : i.val < k <;> by_cases hx : i.val < upperCount y x <;>
    simp [entry,lt_min_iff,Set.indicator,upperOrder_exceeds,hk,hx]

private theorem upperIndicator_integrable (l a : ℝ) :
    IntegrableOn ((Iio a).indicator (fun _ => (1:ℝ))) (Ioi l) := by
  apply (integrable_indicator_iff measurableSet_Iio).2
  exact integrableOn_const (hC := by finiteness) (hs := by
    rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)

theorem cappedCount_integrableOn (y : Reports n) (k : ℕ) (l : ℝ) :
    IntegrableOn (fun x => min (k:ℝ) (upperCount y x)) (Ioi l) := by
  simp_rw [cappedCount_eq_sum]
  exact integrable_finsetSum _ fun i _ =>
    (upperIndicator_integrable l (upperOrder i y)).const_mul (entry k i)

theorem cappedCount_integral (y : Reports n) (k : ℕ) (l : ℝ) :
    (∫ x in Ioi l, min (k:ℝ) (upperCount y x)) =
      ∑ i : Fin n, entry k i * max (upperOrder i y-l) 0 := by
  simp_rw [cappedCount_eq_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (upperIndicator_integrable l (upperOrder i y)).const_mul (entry k i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo]

theorem topAverage_eq_cappedCount_integral (y : Reports n) {k : ℕ} (hk : 0 < k) {l : ℝ}
    (hy : k ≤ upperCount y l) :
    l+(∫ x in Ioi l, min (k:ℝ) (upperCount y x))/k =
      -average k id (fun i => -y i) := by
  rw [cappedCount_integral]
  have he : (∑ i : Fin n, entry k i * max (upperOrder i y-l) 0) =
      ∑ i : Fin n, entry k i * (upperOrder i y-l) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · rw [max_eq_left (sub_nonneg.mpr ((upperOrder_exceeds i y l).mpr (hi.trans_le hy)).le)]
    · simp [entry,hi]
  rw [he]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,entry_count (hy.trans (upperCount_le y l))]
  simp only [average,total,id_eq,upperOrder,mul_neg,Finset.sum_neg_distrib]
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

theorem rawTailMidpoint_eq_cappedCount_integrals (y : Reports n) {k : ℕ} (hk : 0 < k) {l : ℝ}
    (hupper : k ≤ upperCount y l) (hlower : k ≤ upperCount (fun i => -y i) l) :
    rawTailMidpoint k y =
      ((∫ x in Ioi l, min (k:ℝ) (upperCount y x)) -
        (∫ x in Ioi l, min (k:ℝ) (upperCount (fun i => -y i) x)))/(2*k) := by
  have hu := topAverage_eq_cappedCount_integral y hk hupper
  have hl := topAverage_eq_cappedCount_integral (fun i => -y i) hk hlower
  simp only [neg_neg] at hl
  let a := ∫ x in Ioi l, min (k:ℝ) (upperCount y x)
  let b := ∫ x in Ioi l, min (k:ℝ) (upperCount (fun i => -y i) x)
  change l+a/k = -average k id (fun i => -y i) at hu
  change l+b/k = -average k id y at hl
  change rawTailMidpoint k y = (a-b)/(2*k)
  calc
    _ = ((l+a/k)-(l+b/k))/2 := by
      unfold rawTailMidpoint
      linarith only [hu,hl]
    _ = _ := by
      rw [show (l+a/(k:ℝ))-(l+b/k) = a/k-b/k by ring,
        ← sub_div,div_div,mul_comm (k:ℝ) 2]

end Ranks
end
end V8.RealModel
