import V8Math.TreeTailIntegral
import Mathlib.Order.Interval.Set.Union

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ}

def weightedUpperCount (w y : Reports n) (x : ℝ) : ℝ :=
  ∑ i, if x < y i then w i else 0

theorem weightedUpperCount_meas (n : ℕ) :
    Measurable (fun p : (Reports n × Reports n) × ℝ => weightedUpperCount p.1.1 p.1.2 p.2) := by
  unfold weightedUpperCount
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_snd
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)) measurable_const

private def tailBreakpointData (l : ℝ) (y : Reports n) : Reports (n+1) :=
  Fin.cons l (fun i => max l (y i))

def weightedBreakpoint (l : ℝ) (y : Reports n) (i : Fin (n+1)) : ℝ :=
  order i (tailBreakpointData l y)

private theorem weightedBreakpoint_monotone (l : ℝ) (y : Reports n) :
    Monotone (weightedBreakpoint l y) := order_mono (tailBreakpointData l y)

private theorem weightedBreakpoint_ge (l : ℝ) (y : Reports n) (i : Fin (n+1)) :
    l ≤ weightedBreakpoint l y i := by
  unfold weightedBreakpoint order
  exact Fin.cases (motive := fun j => l ≤ tailBreakpointData l y j)
    (le_refl l) (fun _ => le_max_left _ _) _

private theorem weightedBreakpoint_first (l : ℝ) (y : Reports n) :
    weightedBreakpoint l y 0 = l := by
  let d := tailBreakpointData l y
  let i := (Tuple.sort d).symm (0 : Fin (n+1))
  have he : weightedBreakpoint l y i = l := by
    change d ((Tuple.sort d) ((Tuple.sort d).symm 0)) = l
    simp only [Equiv.apply_symm_apply,d,tailBreakpointData,Fin.cons_zero]
  have hh := weightedBreakpoint_monotone l y (show (0:Fin (n+1)) ≤ i from Fin.zero_le _)
  rw [he] at hh
  exact le_antisymm hh (weightedBreakpoint_ge l y 0)

private theorem weightedBreakpoint_report (l : ℝ) (y : Reports n) (i : Fin n) :
    ∃ j, weightedBreakpoint l y j = max l (y i) := by
  let d := tailBreakpointData l y
  refine ⟨(Tuple.sort d).symm i.succ,?_⟩
  change d ((Tuple.sort d) ((Tuple.sort d).symm i.succ)) = _
  simp only [Equiv.apply_symm_apply,d,tailBreakpointData,Fin.cons_succ]

private theorem report_le_final_breakpoint (l : ℝ) (y : Reports n) (i : Fin n) :
    y i ≤ weightedBreakpoint l y (Fin.last n) := by
  obtain ⟨j,hj⟩ := weightedBreakpoint_report l y i
  exact (le_max_right l (y i)).trans (hj.symm.trans_le
    (weightedBreakpoint_monotone l y (Fin.le_last _)))

theorem weightedBreakpoint_meas (n : ℕ) (l : ℝ) (i : Fin (n+1)) :
    Measurable (fun y : Reports n => weightedBreakpoint l y i) := by
  apply (order_meas i).comp
  apply Measurable.of_eval
  intro j
  refine Fin.cases ?_ (fun q => ?_) j
  · exact measurable_const
  · simpa only [tailBreakpointData,Fin.cons_succ] using measurable_const.max (measurable_pi_apply q)

private theorem weighted_gap_exists (l : ℝ) (y : Reports n) {x : ℝ}
    (hx : x ∈ Ico l (weightedBreakpoint l y (Fin.last n))) :
    ∃ i : Fin n, x ∈ Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ) := by
  let b (i : ℕ) : ℝ :=
    if h : i ≤ n then weightedBreakpoint l y ⟨i,Nat.lt_succ_of_le h⟩ else l
  have hb0 : b 0 = l := by simp [b,weightedBreakpoint_first]
  have hbn : b n = weightedBreakpoint l y (Fin.last n) := by simp [b,Fin.last]
  have he : x ∈ Ico (b 0) (b n) := by rwa [hb0,hbn]
  have hcover := Ico_subset_biUnion_Ico n b he
  obtain ⟨i,hi⟩ := mem_iUnion.mp hcover
  obtain ⟨hr,hs⟩ := mem_iUnion.mp hi
  have hin := Finset.mem_range.mp hr
  let j : Fin n := ⟨i,hin⟩
  have h₁ : (⟨i,Nat.lt_succ_of_le hin.le⟩ : Fin (n+1)) = j.castSucc := Fin.ext rfl
  have h₂ : (⟨i+1,Nat.lt_succ_of_le (Nat.succ_le_of_lt hin)⟩ : Fin (n+1)) = j.succ := Fin.ext rfl
  refine ⟨j,?_⟩
  simpa only [b,dite_eq_left hin.le,dite_eq_left (Nat.succ_le_of_lt hin),h₁,h₂] using hs

private theorem weighted_gap_unique (l : ℝ) (y : Reports n) {x : ℝ} {i j : Fin n}
    (hi : x ∈ Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ))
    (hj : x ∈ Ico (weightedBreakpoint l y j.castSucc) (weightedBreakpoint l y j.succ)) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh : i.succ ≤ j.castSucc := Nat.succ_le_of_lt h
    exact False.elim (hi.2.not_ge ((weightedBreakpoint_monotone l y hh).trans hj.1))
  · exact h
  · have hh : j.succ ≤ i.castSucc := Nat.succ_le_of_lt h
    exact False.elim (hj.2.not_ge ((weightedBreakpoint_monotone l y hh).trans hi.1))

private theorem weighted_gap_cut (l : ℝ) (y : Reports n) (i j : Fin n) {x : ℝ}
    (hx : x ∈ Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ)) :
    (x < y j) ↔ (weightedBreakpoint l y i.castSucc < y j) := by
  constructor
  · exact hx.1.trans_lt
  · intro h
    obtain ⟨r,hr⟩ := weightedBreakpoint_report l y j
    have hl : l ≤ y j := (weightedBreakpoint_ge l y i.castSucc).trans h.le
    rw [max_eq_right hl] at hr
    have hs : i.castSucc < r := by
      by_contra! hs
      exact h.not_ge (hr.symm.trans_le (weightedBreakpoint_monotone l y hs))
    have hu : i.succ ≤ r := Nat.succ_le_of_lt hs
    exact hx.2.trans_le ((weightedBreakpoint_monotone l y hu).trans_eq hr)

theorem weightedUpperCount_eq_on_gap (l : ℝ) (w y : Reports n) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ)) :
    weightedUpperCount w y x = weightedUpperCount w y (weightedBreakpoint l y i.castSucc) := by
  unfold weightedUpperCount
  apply Finset.sum_congr rfl
  intro j _
  have he := weighted_gap_cut l y i j hx
  by_cases hj : x < y j
  · rw [ite_eq_left hj,ite_eq_left (he.mp hj)]
  · rw [ite_eq_right hj,ite_eq_right (fun h => hj (he.mpr h))]

/-- The deterministic weighted decoder, evaluated at the lower end of each interval. -/
def weightedTailIntegral (cap l : ℝ) (w y : Reports n) : ℝ :=
  ∑ i : Fin n, (weightedBreakpoint l y i.succ - weightedBreakpoint l y i.castSucc) *
    min cap (weightedUpperCount w y (weightedBreakpoint l y i.castSucc))

theorem weightedTailIntegral_meas (n : ℕ) (cap l : ℝ) :
    Measurable (fun p : Reports n × Reports n => weightedTailIntegral cap l p.1 p.2) := by
  unfold weightedTailIntegral
  apply Finset.measurable_fun_sum
  intro i _
  have hlo : Measurable (fun p : Reports n × Reports n => weightedBreakpoint l p.2 i.castSucc) :=
    (weightedBreakpoint_meas n l i.castSucc).comp measurable_snd
  have hhi : Measurable (fun p : Reports n × Reports n => weightedBreakpoint l p.2 i.succ) :=
    (weightedBreakpoint_meas n l i.succ).comp measurable_snd
  exact (hhi.sub hlo).mul (measurable_const.min ((weightedUpperCount_meas n).comp
    (measurable_id.prodMk hlo)))

private theorem weightedCap_segment_sum (cap l : ℝ) (w y : Reports n) (hcap : 0 ≤ cap)
    {x : ℝ} (hx : l ≤ x) :
    min cap (weightedUpperCount w y x) =
      ∑ i : Fin n, min cap (weightedUpperCount w y (weightedBreakpoint l y i.castSucc)) *
        (Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ)).indicator
          (fun _ => (1:ℝ)) x := by
  by_cases hlast : x < weightedBreakpoint l y (Fin.last n)
  · obtain ⟨i,hi⟩ := weighted_gap_exists l y ⟨hx,hlast⟩
    rw [weightedUpperCount_eq_on_gap l w y i hi,Finset.sum_eq_single i]
    · rw [indicator_of_mem hi,mul_one]
    · intro j _ hji
      rw [indicator_of_notMem (fun hj => hji (weighted_gap_unique l y hj hi)),mul_zero]
    · simp
  · have hz : weightedUpperCount w y x = 0 := by
      unfold weightedUpperCount
      exact Finset.sum_eq_zero fun i _ =>
        ite_eq_right (not_lt_of_ge ((report_le_final_breakpoint l y i).trans (not_lt.mp hlast)))
    rw [hz,min_eq_right hcap]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hn : x ∉ Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ) :=
      fun hi => hlast (hi.2.trans_le (weightedBreakpoint_monotone l y (Fin.le_last _)))
    rw [indicator_of_notMem hn,mul_zero]

private theorem weightedSegment_integrable (l lo hi : ℝ) (hlo : l ≤ lo) :
    IntegrableOn ((Ico lo hi).indicator (fun _ => (1:ℝ))) (Ici l) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (hC := by finiteness) (hs := by
    have hs : Ico lo hi ⊆ Ici l := fun x hx => hlo.trans hx.1
    rw [Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr hs,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top)

theorem weightedCap_integrableOn (cap l : ℝ) (w y : Reports n) (hcap : 0 ≤ cap) :
    IntegrableOn (fun x => min cap (weightedUpperCount w y x)) (Ioi l) := by
  have hh : IntegrableOn (fun x => ∑ i : Fin n,
      min cap (weightedUpperCount w y (weightedBreakpoint l y i.castSucc)) *
        (Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ)).indicator
          (fun _ => (1:ℝ)) x) (Ici l) := by
    exact integrable_finsetSum _ fun i _ =>
      (weightedSegment_integrable l _ _ (weightedBreakpoint_ge l y _)).const_mul _
  have he : IntegrableOn (fun x => min cap (weightedUpperCount w y x)) (Ici l) :=
    hh.congr ((ae_restrict_mem measurableSet_Ici).mono
      (fun _ hx => (weightedCap_segment_sum cap l w y hcap hx).symm))
  exact he.mono_set Ioi_subset_Ici_self

theorem weightedTailIntegral_eq (cap l : ℝ) (w y : Reports n) (hcap : 0 ≤ cap) :
    weightedTailIntegral cap l w y = ∫ x in Ioi l, min cap (weightedUpperCount w y x) := by
  symm
  rw [setIntegral_congr_set Ioi_ae_eq_Ici]
  calc
    _ = ∫ x in Ici l, ∑ i : Fin n, min cap (weightedUpperCount w y (weightedBreakpoint l y i.castSucc)) *
        (Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ)).indicator
          (fun _ => (1:ℝ)) x :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono
        (fun _ hx => weightedCap_segment_sum cap l w y hcap hx))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ =>
        (weightedSegment_integrable l _ _ (weightedBreakpoint_ge l y _)).const_mul _)]
      apply Finset.sum_congr rfl
      intro i _
      have hs : Ico (weightedBreakpoint l y i.castSucc) (weightedBreakpoint l y i.succ) ⊆ Ici l :=
        fun x hx => (weightedBreakpoint_ge l y _).trans hx.1
      rw [integral_const_mul,setIntegral_indicator measurableSet_Ico,inter_eq_right.mpr hs,
        setIntegral_const,smul_eq_mul,mul_one,
        Real.volume_real_Ico_of_le (weightedBreakpoint_monotone l y (Fin.castSucc_le_succ _)),
        mul_comm]

theorem weightedUpperCount_ones (y : Reports n) (x : ℝ) :
    weightedUpperCount (fun _ => 1) y x = (upperCount y x:ℝ) := by
  rw [weightedUpperCount,upperCount_eq,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x < y i <;> simp [h]

theorem weightedTailIntegral_ones (y : Reports n) (k : ℕ) (l : ℝ) :
    weightedTailIntegral k l (fun _ => 1) y =
      ∑ i : Fin n, entry k i * max (upperOrder i y-l) 0 := by
  rw [weightedTailIntegral_eq _ _ _ _ (Nat.cast_nonneg k)]
  simp_rw [weightedUpperCount_ones]
  exact cappedCount_integral y k l

theorem weightedUpperCount_congr_reports (w y z : Reports n)
    (h : ∀ i, w i ≠ 0 → y i = z i) (x : ℝ) :
    weightedUpperCount w y x = weightedUpperCount w z x := by
  unfold weightedUpperCount
  apply Finset.sum_congr rfl
  intro i _
  by_cases h0 : w i = 0
  · simp [h0]
  · rw [h i h0]

theorem weightedTailIntegral_congr_reports (cap l : ℝ) (w y z : Reports n) (hcap : 0 ≤ cap)
    (h : ∀ i, w i ≠ 0 → y i = z i) :
    weightedTailIntegral cap l w y = weightedTailIntegral cap l w z := by
  rw [weightedTailIntegral_eq cap l w y hcap,weightedTailIntegral_eq cap l w z hcap]
  exact integral_congr_ae (ae_of_all _ (fun x => congrArg (min cap)
    (weightedUpperCount_congr_reports w y z h x)))

def weightedTailMidpoint (k : ℕ) (l : ℝ) (w y : Reports n) : ℝ :=
  (weightedTailIntegral k l w y-weightedTailIntegral k l w (fun i => -y i))/(2*k)

theorem weightedTailMidpoint_meas (n k : ℕ) (l : ℝ) :
    Measurable (fun p : Reports n × Reports n => weightedTailMidpoint k l p.1 p.2) := by
  have hm : Measurable (fun p : Reports n × Reports n => (p.1,fun i => -p.2 i)) :=
    measurable_fst.prodMk (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).neg)
  exact ((weightedTailIntegral_meas n k l).sub ((weightedTailIntegral_meas n k l).comp hm)).div_const _

theorem weightedTailMidpoint_congr_reports (k : ℕ) (l : ℝ) (w y z : Reports n)
    (h : ∀ i, w i ≠ 0 → y i = z i) :
    weightedTailMidpoint k l w y = weightedTailMidpoint k l w z := by
  unfold weightedTailMidpoint
  rw [weightedTailIntegral_congr_reports k l w y z (Nat.cast_nonneg k) h,
    weightedTailIntegral_congr_reports k l w (fun i => -y i) (fun i => -z i) (Nat.cast_nonneg k)
      (fun i hi => congrArg Neg.neg (h i hi))]

theorem weightedTailMidpoint_ones_eq_raw (y : Reports n) {k : ℕ} (hk : 0 < k) {l : ℝ}
    (hupper : k ≤ upperCount y l) (hlower : k ≤ upperCount (fun i => -y i) l) :
    weightedTailMidpoint k l (fun _ => 1) y = rawTailMidpoint k y := by
  rw [weightedTailMidpoint,weightedTailIntegral_eq _ _ _ _ (Nat.cast_nonneg k),
    weightedTailIntegral_eq _ _ _ _ (Nat.cast_nonneg k),
    rawTailMidpoint_eq_cappedCount_integrals y hk hupper hlower]
  simp_rw [weightedUpperCount_ones]

end Ranks
end
end V8.RealModel
