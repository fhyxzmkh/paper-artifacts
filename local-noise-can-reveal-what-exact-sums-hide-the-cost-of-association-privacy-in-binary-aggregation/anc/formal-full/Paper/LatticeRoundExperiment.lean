import Paper.LatticeCellExperiment
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false

namespace Paper

open MeasureTheory

theorem measurable_latticeRound (a d : ℝ) : Measurable (latticeRound a d) := by
  unfold latticeRound
  exact (((measurable_id.sub_const a).div_const d).add_const (1/2)).floor

theorem latticeRound_eq_of_mem_cell {a d z : ℝ} (hd : 0 < d) (k : ℤ)
    (hz : z ∈ latticeCell a d k) : latticeRound a d z = k := by
  apply (latticeRound_eq_iff hd k).2
  simpa only [latticeCell,Set.mem_Ico, mul_comm d] using hz

theorem latticeCellNoise_integral_round (a d : ℝ) (hd : 0 < d) (k : ℤ) (f : ℤ → ℝ) :
    (∫ z, f (latticeRound a d z) ∂latticeCellNoise a d k) = f k := by
  rw [latticeCellNoise_integral _ _ hd]
  have he : (fun z => f (latticeRound a d z)) =ᵐ[volume.restrict (latticeCell a d k)] fun _ => f k := by
    filter_upwards [ae_restrict_mem (latticeCell_measurable a d k)] with z hz
    exact congrArg f (latticeRound_eq_of_mem_cell hd k hz)
  rw [integral_congr_ae he, integral_const, measureReal_def, Measure.restrict_apply_univ,
    latticeCell_volume _ _ hd, ENNReal.toReal_ofReal hd.le, smul_eq_mul]
  field_simp

theorem latticeJitterDensity_integral_round {α : Type*} [Fintype α] (p : α → ℝ)
    (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (f : ℤ → ℝ) {L : ℝ}
    (hBound : ∀ k, |f k| ≤ L) :
    (∫ z, latticeJitterDensity p X a d z * f (latticeRound a d z)) =
      ∑ i, p i * f (X i) := by
  change (∫ z, latticeJitterDensity p X a d z * (f ∘ latticeRound a d) z) = _
  rw [latticeJitterDensity_expectation p X a d hd _
    ((measurable_of_countable f).comp (measurable_latticeRound a d))
    (fun z => hBound (latticeRound a d z))]
  change (∑ i, p i * ∫ z, f (latticeRound a d z) ∂latticeCellNoise a d (X i)) = _
  simp only [latticeCellNoise_integral_round _ _ hd]

end Paper
