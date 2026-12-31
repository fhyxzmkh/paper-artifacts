import V8Math.ScreenGridQuantile
import V8Math.ScreenGridCellsFast
import V8Math.OrderLp

open MeasureTheory Set Real
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def truncatedQuantile (μ : Measure ℝ) (B θ : ℝ) (u : ℝ) :=
  if u < θ then upperQuantile μ B u else 0

theorem truncatedQuantile_range (μ : Measure ℝ) {B : ℝ} (hB : 0 ≤ B) (θ u : ℝ) :
    truncatedQuantile μ B θ u ∈ Icc 0 B := by
  unfold truncatedQuantile
  split_ifs
  · exact upperQuantile_mem μ hB _
  · exact ⟨le_rfl,hB⟩

theorem truncatedQuantile_antitone (μ : Measure ℝ) {B : ℝ} (hB : 0 ≤ B) (θ : ℝ) :
    Antitone (truncatedQuantile μ B θ) := by
  intro u v huv
  unfold truncatedQuantile
  by_cases hv : v < θ
  · rw [ite_eq_left hv,ite_eq_left (huv.trans_lt hv)]
    exact upperQuantile_antitone μ hB huv
  · rw [ite_eq_right hv]
    exact (truncatedQuantile_range μ hB θ u).1

theorem truncatedQuantile_cell {μ : Measure ℝ} {B θ u l h a b : ℝ}
    (hu : u ∈ Ico a b) (hb : b ≤ θ) (hl : 0 ≤ l) (hL : l < B)
    (hh : 0 ≤ h) (hSL : b ≤ survival μ l)
    (hSH : h = B ∨ survival μ h ≤ a) :
    truncatedQuantile μ B θ u ∈ Icc l h := by
  rw [truncatedQuantile,ite_eq_left (hu.2.trans_le hb)]
  constructor
  · exact ((lt_upperQuantile_iff μ hl hL).mpr (hu.2.trans_le hSL)).le
  · by_cases hH : h < B
    · rw [← not_lt,lt_upperQuantile_iff μ hh hH]
      rcases hSH with hEq|hSH
      · exact (hH.ne hEq).elim
      · exact not_lt.mpr (hSH.trans hu.1)
    · exact (upperQuantile_mem μ (hl.trans hL.le) u).2.trans (le_of_not_gt hH)

theorem rankAverage_mem {n k : ℕ} {B : ℝ} {f : ℝ → ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, f x ∈ Icc 0 B) (u : Reports n) :
    Ranks.average k f u ∈ Icc 0 B := by
  constructor
  · unfold Ranks.average Ranks.total
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by unfold Ranks.entry; split <;> norm_num) (hf _).1) (Nat.cast_nonneg k)
  by_cases hk : 0 < k
  · have hK : 0 < (k:ℝ) := by exact_mod_cast hk
    unfold Ranks.average Ranks.total
    apply (div_le_iff₀ hK).2
    calc
      _ ≤ ∑ i : Fin n, if i.val < k then B else 0 :=
        Finset.sum_le_sum fun i _ => by
          by_cases hi : i.val < k
          · simpa only [Ranks.entry,ite_eq_left hi,one_mul] using (hf (Ranks.order i u)).2
          · simp only [Ranks.entry,ite_eq_right hi,zero_mul,le_rfl]
      _ = ((min k n:ℕ):ℝ)*B := by
        rw [← Finset.sum_filter,Finset.sum_const,Fin.card_filter_val_lt,nsmul_eq_mul,min_comm n k]
      _ ≤ B*(k:ℝ) := by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left k n) hB
  · have hK : k=0 := by omega
    simp [hK,Ranks.average,hB]

theorem rankAverage_truncated_eq {n k : ℕ} (μ : Measure ℝ) (B θ : ℝ) (u : Reports n)
    (hu : k ≤ Ranks.below u θ) :
    Ranks.average k (truncatedQuantile μ B θ) u =
      Ranks.average k (upperQuantile μ B) u := by
  unfold Ranks.average Ranks.total
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · have h := (Ranks.order_lt i u θ).2 (hi.trans_le hu)
    simp only [truncatedQuantile,ite_eq_left h]
  · simp only [Ranks.entry,ite_eq_right hi,zero_mul]

end ScreenGrid
end
end V8.RealModel