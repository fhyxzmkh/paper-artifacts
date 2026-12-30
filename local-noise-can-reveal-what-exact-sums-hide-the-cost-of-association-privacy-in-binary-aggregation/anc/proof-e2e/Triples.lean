import Paper.Model
import CountableIID
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Preprint.Triple

abbrev X := Fin 3 → Bool
def s (z : X) (i : Fin 3) : ℤ := if z i then 1 else -1
def allowed (y : X) : ℤ := if |∑ i, s y i| = 1 then 1 else 0
def cov6 (i j : Fin 3) := ∑ y : X, allowed y * s y i * s y j
def inv4 (i j : Fin 3) : ℤ := 3 * (1 + if i = j then 1 else 0)
def inner4 (z y : X) := ∑ i, ∑ j, s z i * inv4 i j * s y j
def num (z y : X) := allowed y * (12 + ∑ i, ∑ j,
  s z i * (1 + if i = j then 1 else 0) * s y j)

theorem covariance :
    (∑ y : X, allowed y) = 6 ∧
    (∀ i j, cov6 i j = if i = j then 6 else -2) ∧
    (∀ i, ∑ j, inv4 i j = 12) ∧
    (∀ i j : Fin 3, (∑ k, cov6 i k * inv4 k j) = if i = j then 24 else 0) := by
  decide +kernel

theorem kernel :
    (∀ z y, |inner4 z y| ≤ 36 ∧ 0 ≤ num z y ∧
      3 * num z y = allowed y * (36 + inner4 z y)) ∧
    (∀ z, (∑ y, num z y) = 72) ∧
    (∀ z i, (∑ y, num z y * s y i) = 8 * s z i) ∧
    (∀ y, (∑ z, num z y) = 96 * allowed y) ∧
    (∀ y, (∑ j, if (∑ i, s y i) - s y j = 0 then (1:ℤ) else 0) = 2 * allowed y) := by
  decide +kernel

noncomputable section
open Paper
def transition : Channel 3 where
  weight z y := (num z y:ℝ)/72
  nonneg z y := div_nonneg (by exact_mod_cast (kernel.1 z y).2.1) (by norm_num)
  mass z := by
    rw [← Finset.sum_div, ← Int.cast_sum, kernel.2.1 z]
    norm_num

theorem formula (z y : X) :
    transition.weight z y = (allowed y:ℝ) / 6 * (1 + (inner4 z y:ℝ)/4/9) := by
  have h : (3:ℝ) * num z y = (allowed y:ℝ) * (36 + (inner4 z y:ℝ)) := by
    exact_mod_cast (kernel.1 z y).2.2
  change (num z y:ℝ)/72 = _
  linarith

theorem gain : Calibrated transition (fun _ => 1/9) := by
  have hs (z : X) (i : Fin 3) : sign (z i) = (s z i : ℝ) := by
    simp [s,sign]
  intro i
  refine ⟨by norm_num, fun z => ?_⟩
  simp only [transition,hs,div_mul_eq_mul_div,← Finset.sum_div,← Int.cast_mul,
    ← Int.cast_sum,kernel.2.2.1]
  push_cast
  ring

theorem marginal (y : X) : uniformAverage transition y = (allowed y:ℝ) / 6 := by
  have hc : Fintype.card (Row 3) = 8 := by decide +kernel
  simp only [uniformAverage,transition,hc,← Finset.sum_div,← Int.cast_sum,kernel.2.2.2.1]
  push_cast
  ring
end
end Preprint.Triple
