import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

noncomputable def latticeRound (origin spacing z : ℝ) : ℤ :=
  ⌊(z-origin)/spacing + 1/2⌋

theorem latticeRound_eq_iff {origin spacing z : ℝ} (hs : 0 < spacing) (k : ℤ) :
    latticeRound origin spacing z = k ↔
      origin + (k : ℝ)*spacing - spacing/2 ≤ z ∧
        z < origin + (k : ℝ)*spacing + spacing/2 := by
  unfold latticeRound
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨hl,hu⟩
    have hl' : (k : ℝ)-1/2 ≤ (z-origin)/spacing := by linarith
    have hu' : (z-origin)/spacing < (k : ℝ)+1/2 := by linarith
    have h₁ := (le_div_iff₀ hs).mp hl'
    have h₂ := (div_lt_iff₀ hs).mp hu'
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rintro ⟨hl,hu⟩
    have h₁ : ((k : ℝ)-1/2)*spacing ≤ z-origin := by linarith only [hl]
    have h₂ : z-origin < ((k : ℝ)+1/2)*spacing := by linarith only [hu]
    have hl' := (le_div_iff₀ hs).mpr h₁
    have hu' := (div_lt_iff₀ hs).mpr h₂
    exact ⟨by linarith only [hl'],by linarith only [hu']⟩

theorem latticeRound_center_jitter {origin spacing jit : ℝ} (hs : 0 < spacing)
    (k : ℤ) (hj : jit ∈ Set.Ico (-(spacing/2)) (spacing/2)) :
    latticeRound origin spacing (origin + (k : ℝ)*spacing + jit) = k := by
  exact (latticeRound_eq_iff hs k).mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩

end Paper
