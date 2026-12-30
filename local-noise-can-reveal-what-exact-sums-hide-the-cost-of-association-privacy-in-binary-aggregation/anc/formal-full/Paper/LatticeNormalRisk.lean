import Paper.LatticeRoundExperiment
import Paper.NormalDensityTransfer
import Paper.SharpHighLower

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory

theorem signedSquare_loss_bound {a θ : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : |(a-θ)^2| ≤ 4 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have he : |a-θ| ≤ 2 := abs_le.2 ⟨by linarith [ha.1,hθ.2],by linarith [ha.2,hθ.1]⟩
  have h := (sq_le_sq₀ (abs_nonneg (a-θ)) (by norm_num : (0 : ℝ) ≤ 2)).2 he
  norm_num [sq_abs] at h
  exact h

theorem gaussian_round_loss_le_lattice_loss {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (s : ℝ)
    (f : ℤ → ℝ) (hf : ∀ k, f k ∈ Set.Icc (-1 : ℝ) 1)
    {θ τ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hTV : (∫ z, |latticeJitterDensity p X a d z - standardNormalDensity (z-s)|) ≤ τ) :
    (∫ z, (f (latticeRound a d z)-θ)^2 ∂gaussianReal s 1) ≤
      (∑ k, p k*(f (X k)-θ)^2)+4*τ := by
  let l (k : ℤ) := (f k-θ)^2
  have hL (k : ℤ) : |l k| ≤ 4 := signedSquare_loss_bound (hf k) hθ
  have hm : Measurable (fun z => l (latticeRound a d z)) :=
    (measurable_of_countable l).comp (measurable_latticeRound a d)
  have H := bounded_loss_density_transfer volume (latticeJitterDensity p X a d)
    (fun z => standardNormalDensity (z-s)) (fun z => l (latticeRound a d z))
    (latticeJitterDensity_integrable p X a d hd) (integrable_standardNormalDensity_translate s)
    hm.aestronglyMeasurable (by norm_num) (ae_of_all _ fun z => hL (latticeRound a d z))
  rw [← gaussianReal_unit_integral_density, latticeJitterDensity_integral_round p X a d hd l hL] at H
  have hu := mul_le_mul_of_nonneg_left hTV (show (0 : ℝ) ≤ 4 by norm_num)
  dsimp only [l] at H
  linarith only [(abs_le.mp H).1, hu]

theorem lattice_averaged_loss_le_gaussian_loss {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : ∀ k, 0 ≤ p k) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (s : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (hRange : ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    {θ τ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hTV : (∫ z, |latticeJitterDensity p X a d z - standardNormalDensity (z-s)|) ≤ τ) :
    (∑ k, p k*((∫ z, f z ∂latticeCellNoise a d (X k))-θ)^2) ≤
      (∫ z, (f z-θ)^2 ∂gaussianReal s 1)+4*τ := by
  have hloss (z : ℝ) : |(f z-θ)^2| ≤ 4 := signedSquare_loss_bound (hRange z) hθ
  have H := bounded_loss_density_transfer volume (latticeJitterDensity p X a d)
    (fun z => standardNormalDensity (z-s)) (fun z => (f z-θ)^2)
    (latticeJitterDensity_integrable p X a d hd) (integrable_standardNormalDensity_translate s)
    ((hf.sub_const _).pow_const 2).aestronglyMeasurable (by norm_num) (ae_of_all _ hloss)
  rw [← gaussianReal_unit_integral_density] at H
  have hu := mul_le_mul_of_nonneg_left hTV (show (0 : ℝ) ≤ 4 by norm_num)
  refine (latticeJitterDensity_deterministic_loss_le p hp X a d hd f hf θ
    (fun z => abs_le.mpr (hRange z)) hloss).trans ?_
  linarith only [(abs_le.mp H).2, hu]

end Paper
