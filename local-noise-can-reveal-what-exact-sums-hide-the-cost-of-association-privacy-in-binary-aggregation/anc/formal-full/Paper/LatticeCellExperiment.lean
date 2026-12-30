import Paper.LatticeRiskTransfer
import Mathlib.Probability.UniformOn

set_option autoImplicit false

namespace Paper

open MeasureTheory

noncomputable def latticeCellNoise (a d : ℝ) (k : ℤ) : Measure ℝ :=
  (ENNReal.ofReal d)⁻¹ • volume.restrict (latticeCell a d k)

theorem latticeCellNoise_isProbabilityMeasure (a d : ℝ) (hd : 0 < d) (k : ℤ) :
    IsProbabilityMeasure (latticeCellNoise a d k) := by
  constructor
  rw [latticeCellNoise, smul_apply, Measure.restrict_apply_univ,
    latticeCell_volume _ _ hd, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr hd).ne'
  · exact ENNReal.ofReal_ne_top

theorem latticeCellNoise_integral (a d : ℝ) (hd : 0 < d) (k : ℤ) (f : ℝ → ℝ) :
    (∫ z, f z ∂latticeCellNoise a d k) = d⁻¹ * ∫ z in latticeCell a d k, f z := by
  rw [latticeCellNoise, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hd.le,
    smul_eq_mul]

theorem latticeCellNoise_integrable_of_bounded (a d : ℝ) (hd : 0 < d) (k : ℤ)
    (f : ℝ → ℝ) (hf : Measurable f) {L : ℝ} (hBound : ∀ z, |f z| ≤ L) :
    Integrable f (latticeCellNoise a d k) := by
  let _ := latticeCellNoise_isProbabilityMeasure a d hd k
  apply (integrable_const L).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun z => hBound z

theorem latticeJitterDensity_expectation {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d)
    (f : ℝ → ℝ) (hf : Measurable f) {L : ℝ} (hBound : ∀ z, |f z| ≤ L) :
    (∫ z, latticeJitterDensity p X a d z * f z) =
      ∑ i, p i * ∫ z, f z ∂latticeCellNoise a d (X i) := by
  have hi (i : α) : IntegrableOn f (latticeCell a d (X i)) := by
    have hμ : (volume : Measure ℝ) (latticeCell a d (X i)) ≠ ⊤ :=
      (latticeCell_volume _ _ hd _).trans_ne ENNReal.ofReal_ne_top
    apply (integrableOn_const (C := L) hμ).mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun z => hBound z
  unfold latticeJitterDensity
  simp only [Finset.sum_mul]
  have he (i : α) (z : ℝ) : (latticeCell a d (X i)).indicator (fun _ => p i/d) z*f z =
      (latticeCell a d (X i)).indicator (fun z => p i/d*f z) z := by
    by_cases hz : z ∈ latticeCell a d (X i)
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz,zero_mul]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (latticeCell_measurable _ _ _),integral_const_mul,
      latticeCellNoise_integral _ _ hd]
    ring
  · intro i _
    rw [integrable_indicator_iff (latticeCell_measurable _ _ _)]
    exact (hi i).const_mul _

theorem latticeJitterDensity_deterministic_loss_le {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (X : α → ℤ) (a d : ℝ) (hd : 0 < d)
    (f : ℝ → ℝ) (hf : Measurable f) (θ : ℝ)
    {L U : ℝ} (hfBound : ∀ z, |f z| ≤ L) (hLoss : ∀ z, |(f z-θ)^2| ≤ U) :
    (∑ i, p i * ((∫ z, f z ∂latticeCellNoise a d (X i))-θ)^2) ≤
      ∫ z, latticeJitterDensity p X a d z * (f z-θ)^2 := by
  rw [latticeJitterDensity_expectation p X a d hd _ ((hf.sub_const _).pow_const 2) hLoss]
  exact square_error_jitter_count_average_le p hp (fun i => latticeCellNoise a d (X i))
    (fun i => latticeCellNoise_isProbabilityMeasure a d hd (X i))
    f θ (fun i => latticeCellNoise_integrable_of_bounded _ _ hd _ f hf hfBound)
    (fun i => latticeCellNoise_integrable_of_bounded _ _ hd _ _ ((hf.sub_const _).pow_const 2) hLoss)

end Paper
