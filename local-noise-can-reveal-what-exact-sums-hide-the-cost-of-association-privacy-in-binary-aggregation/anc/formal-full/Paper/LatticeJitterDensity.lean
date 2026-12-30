import Paper.LatticeRounding
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace Paper

open MeasureTheory

noncomputable def latticeCell (a d : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico (a+d*(k : ℝ)-d/2) (a+d*(k : ℝ)+d/2)

theorem latticeCell_measurable (a d : ℝ) (k : ℤ) : MeasurableSet (latticeCell a d k) :=
  measurableSet_Ico

theorem latticeCell_volume (a d : ℝ) (_hd : 0 < d) (k : ℤ) :
    volume (latticeCell a d k) = ENNReal.ofReal d := by
  unfold latticeCell
  rw [Real.volume_Ico]
  congr 1
  ring

noncomputable def latticeJitterDensity {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d z : ℝ) : ℝ :=
  ∑ i, (latticeCell a d (X i)).indicator (fun _ => p i/d) z

theorem latticeJitterDensity_eq_mass {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (z : ℝ) :
    latticeJitterDensity p X a d z =
      (∑ i, if X i = latticeRound a d z then p i else 0)/d := by
  unfold latticeJitterDensity
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h : z ∈ latticeCell a d (X i) ↔ X i = latticeRound a d z := by
    rw [eq_comm, latticeRound_eq_iff hd]
    unfold latticeCell
    simp only [Set.mem_Ico, mul_comm d]
  by_cases hi : X i = latticeRound a d z
  · rw [Set.indicator_of_mem (h.mpr hi), ite_eq_left hi]
  · rw [Set.indicator_of_notMem (fun hz => hi (h.mp hz)), ite_eq_right hi, zero_div]

theorem latticeJitterDensity_nonneg {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (z : ℝ) :
    0 ≤ latticeJitterDensity p X a d z := by
  rw [latticeJitterDensity_eq_mass _ _ _ _ hd]
  apply div_nonneg _ hd.le
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hp i
  · exact le_rfl

theorem latticeJitterDensity_integrable {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) :
    Integrable (latticeJitterDensity p X a d) := by
  apply integrable_finsetSum
  intro i _
  rw [integrable_indicator_iff (latticeCell_measurable _ _ _)]
  refine integrableOn_const ?_ (by finiteness)
  rw [latticeCell_volume _ _ hd]
  exact ENNReal.ofReal_ne_top

theorem latticeJitterDensity_integral {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) :
    ∫ z, latticeJitterDensity p X a d z = ∑ i, p i := by
  unfold latticeJitterDensity
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_const _ (latticeCell_measurable _ _ _), measureReal_def,
      latticeCell_volume _ _ hd, ENNReal.toReal_ofReal hd.le, smul_eq_mul]
    field_simp
  · intro i _
    rw [integrable_indicator_iff (latticeCell_measurable _ _ _)]
    refine integrableOn_const ?_ (by finiteness)
    rw [latticeCell_volume _ _ hd]
    exact ENNReal.ofReal_ne_top

theorem latticeRound_center_dist_le {a d z : ℝ} (hd : 0 < d) :
    |a+d*(latticeRound a d z : ℝ)-z| ≤ d/2 := by
  have h := (latticeRound_eq_iff (origin := a) (z := z) hd _).mp rfl
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

end Paper
