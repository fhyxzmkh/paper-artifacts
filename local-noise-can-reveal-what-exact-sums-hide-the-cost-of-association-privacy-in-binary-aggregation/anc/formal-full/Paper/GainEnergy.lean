import Paper.Subcube
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem calibrated_gain_energy (Q : Channel T) (μ : Fin T → ℝ) (ε : ℝ)
    (hp : PureLDP Q ε) (hc : Calibrated Q μ) : ∑ t, (μ t) ^ 2 ≤ Real.exp ε - 1 := by
  classical
  let q := averagedMask Q
  let s : Finset (Finset (Fin T)) := Finset.univ.image fun t : Fin T => ({t} : Finset (Fin T))
  have hnot : ∅ ∉ s := by simp [s]
  have hsubset : insert ∅ s ⊆ (Finset.univ : Finset (Finset (Fin T))) := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun I => (q.moment I) ^ 2)
    hsubset (fun _ _ _ => sq_nonneg _)
  have hparse := walsh_parseval q.density
  simp only [q.walshCoeff_density] at hparse
  rw [hparse] at hsum
  have hb := hsum.trans (averagedMask_density_sq Q ε hp)
  rw [Finset.sum_insert hnot, q.moment_empty, one_pow] at hb
  unfold s at hb
  rw [Finset.sum_image Finset.singleton_injective.injOn] at hb
  simp only [q.moment_singleton] at hb
  change 1 + ∑ t, ((averagedMask Q).gain t) ^ 2 ≤ Real.exp ε at hb
  simp only [averagedMask_gain Q μ hc] at hb
  linarith

theorem normalized_total_gain_le (Q : Channel T) (μ : Fin T → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hT : 0 < T) (hp : PureLDP Q ε) (hc : Calibrated Q μ) :
    (∑ t, μ t) / Real.sqrt T ≤ Real.sqrt (Real.exp ε - 1) := by
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  apply (div_le_iff₀ hs).2
  have hex : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 (Real.one_le_exp_iff.2 hε)
  apply (sq_le_sq₀ (Finset.sum_nonneg fun t _ => (hc t).1.le)
    (mul_nonneg (Real.sqrt_nonneg _) hs.le)).1
  rw [mul_pow, Real.sq_sqrt hex, Real.sq_sqrt (Nat.cast_nonneg T)]
  calc
    (∑ t, μ t) ^ 2 ≤ (T : ℝ) * ∑ t, μ t ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := μ)
    _ ≤ (Real.exp ε - 1) * (T : ℝ) := by
      rw [mul_comm (Real.exp ε - 1)]
      exact mul_le_mul_of_nonneg_left (calibrated_gain_energy Q μ ε hp hc) (Nat.cast_nonneg _)

end Paper