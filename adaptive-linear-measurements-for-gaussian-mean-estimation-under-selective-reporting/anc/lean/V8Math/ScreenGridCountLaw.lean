import V8Math.ScreenGridMoments
import V8Math.OrderSample

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

private theorem below_antitone_index {n : ℕ} (y : Reports n) : Monotone (Ranks.below y) := by
  intro a b hab
  unfold Ranks.below
  apply Finset.sum_le_sum
  intro i _
  by_cases h : y i < a
  · simp [h,h.trans_le hab]
  · simp [h]

private theorem below_le_size {n : ℕ} (y : Reports n) (a : ℝ) : Ranks.below y a ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := by
      unfold Ranks.below
      apply Finset.sum_le_sum
      intro i _
      split <;> decide
    _ = n := by simp

theorem cappedMoment_integral (n k j : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (∫ y : Reports n, ((min k (Ranks.below y u):ℕ):ℝ)^j ∂uniformSample n) =
      cappedMoment n k j u := by
  let g := fun i : ℕ => (Ranks.event n {i} u).indicator (fun _ : Reports n => ((min k i:ℕ):ℝ)^j)
  have he (y : Reports n) : ((min k (Ranks.below y u):ℕ):ℝ)^j =
      ∑ i ∈ Finset.range (n+1), g i y := by
    let b := Ranks.below y u
    have hb : b ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (below_le_size y u))
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp [g,b,Ranks.event]
    intro i _ hi
    simp [g,b,Ranks.event,Ne.symm hi]
  have hgi (i : ℕ) : Integrable (g i) (uniformSample n) := by
    exact (integrable_const (μ:=uniformSample n) (((min k i:ℕ):ℝ)^j)).indicator (Ranks.event_meas n {i} u)
  rw [cappedMoment]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hgi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show g i = (Ranks.event n {i} u).indicator (fun _ : Reports n => ((min k i:ℕ):ℝ)^j) from rfl,
    integral_indicator (Ranks.event_meas _ _ _),setIntegral_const,smul_eq_mul,mul_comm]
  change _ * Ranks.chance n {i} u = _
  rw [Ranks.chance_eq hu]

def cappedCellCount {n : ℕ} (k : ℕ) (a b : ℝ) (y : Reports n) : ℝ :=
  (min k (Ranks.below y b):ℕ)-(min k (Ranks.below y a):ℕ)

theorem cappedCellCount_integrable {n : ℕ} (k : ℕ) (a b : ℝ) :
    Integrable (cappedCellCount (n:=n) k a b) (uniformSample n) := by
  have h (x : ℝ) : Integrable (fun y : Reports n => (↑(min k (Ranks.below y x)):ℝ))
      (uniformSample n) := by
    refine Integrable.of_bound (μ:=uniformSample n) ?_ (k:ℝ) ?_
    · exact ((measurable_of_countable (fun q : ℕ => ((min k q:ℕ):ℝ))).comp
        (Ranks.below_meas measurable_id measurable_const)).aestronglyMeasurable
    · apply ae_of_all
      intro y
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast min_le_left k (Ranks.below y x)
  exact (h b).sub (h a)

theorem cappedCellCount_integral {n k : ℕ} {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (∫ y, cappedCellCount (n:=n) k a b y ∂uniformSample n) =
      cappedMoment n k 1 b-cappedMoment n k 1 a := by
  unfold cappedCellCount
  have h (x : ℝ) : Integrable (fun y : Reports n => (↑(min k (Ranks.below y x)):ℝ))
      (uniformSample n) := by
    refine Integrable.of_bound (μ:=uniformSample n) ?_ (k:ℝ) ?_
    · exact ((measurable_of_countable (fun q : ℕ => ((min k q:ℕ):ℝ))).comp
        (Ranks.below_meas measurable_id measurable_const)).aestronglyMeasurable
    · apply ae_of_all
      intro y
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast min_le_left k (Ranks.below y x)
  rw [integral_sub (h b) (h a)]
  simp only [← cappedMoment_integral n k 1 hb,← cappedMoment_integral n k 1 ha,pow_one]

theorem count_in_cell {n : ℕ} {a b : ℝ} (hab : a ≤ b) (y : Reports n) :
    ((Ranks.below y b:ℕ):ℝ)-(Ranks.below y a:ℕ) =
      ∑ i : Fin n, if y i ∈ Ico a b then (1:ℝ) else 0 := by
  simp only [Ranks.below,Nat.cast_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : y i < a
  · have hb : y i < b := ha.trans_le hab
    simp [ha,hb,mem_Ico,not_le.mpr ha]
  · by_cases hb : y i < b
    · simp [ha,hb,mem_Ico,le_of_not_gt ha]
    · simp [ha,hb,mem_Ico]

theorem mixed_cappedCellCount_pointwise {n k : ℕ} (hk : 0 < k) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (y : Reports (n+1)) :
    cappedCellCount k a b y*cappedCellCount k c d y =
      ∑ i : Fin (n+1), if y i ∈ Ico a b then
        cappedCellCount (k-1) c d (fun j => y (i.succAbove j)) else 0 := by
  have hcell (i : Fin (n+1)) (hi : y i ∈ Ico a b) :
      cappedCellCount (k-1) c d (fun j => y (i.succAbove j)) = cappedCellCount k c d y := by
    have hbc' : y i < c := hi.2.trans_le hbc
    have hbd' : y i < d := hbc'.trans_le hcd
    have hsplit (x : ℝ) (hx : y i < x) :
        Ranks.below y x = 1+Ranks.below (fun j => y (i.succAbove j)) x := by
      rw [Ranks.below,Fin.sum_univ_succAbove _ i,ite_eq_left hx]
      rfl
    have hm (u : ℕ) : min k (1+u)=1+min (k-1) u := by
      simp only [min_def]
      split_ifs <;> omega
    unfold cappedCellCount
    rw [hsplit c hbc',hsplit d hbd',hm,hm]
    push_cast
    ring
  simp_rw [show ∀ i, (if y i ∈ Ico a b then
      cappedCellCount (k-1) c d (fun j => y (i.succAbove j)) else 0) =
      (if y i ∈ Ico a b then (1:ℝ) else 0)*cappedCellCount k c d y by
        intro i
        split_ifs with hi
        · rw [one_mul,hcell i hi]
        · rw [zero_mul]]
  rw [← Finset.sum_mul,← count_in_cell hab]
  by_cases hC : k ≤ Ranks.below y c
  · have hD := hC.trans (below_antitone_index y hcd)
    simp [cappedCellCount,min_eq_left hC,min_eq_left hD]
  · have hB := ((below_antitone_index y hbc).trans (Nat.le_of_lt (lt_of_not_ge hC)))
    have hA := (below_antitone_index y hab).trans hB
    simp only [cappedCellCount,min_eq_right hB,min_eq_right hA]

end ScreenGrid
end
end V8.RealModel
