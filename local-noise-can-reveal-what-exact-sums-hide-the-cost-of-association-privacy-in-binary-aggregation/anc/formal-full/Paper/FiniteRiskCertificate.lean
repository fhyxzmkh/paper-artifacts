import Paper.FiniteRiskMassEnclosure
import Paper.FiniteRiskRational

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

private theorem transition_comparison_of_close_gain {g g₀ δ : ℝ}
    (hg₀ : g₀ ∈ Set.Icc 0 (1 / 2)) (he : 0 ≤ δ) (hGain : |g - g₀| ≤ δ) (x y : Bool) :
    (1 - 2 * δ) * transition g₀ x y ≤ transition g x y ∧
      transition g x y ≤ (1 + 2 * δ) * transition g₀ x y := by
  obtain ⟨hLo, hHi⟩ := abs_sub_le_iff.mp hGain
  have h₀ : 0 ≤ g₀ := hg₀.1
  have h₁ : g₀ ≤ 1 / 2 := hg₀.2
  have hBase : 1 / 4 ≤ transition g₀ x y := by
    unfold transition
    split <;> linarith
  have hErr : δ / 2 ≤ 2 * δ * transition g₀ x y := by
    nlinarith only [mul_le_mul_of_nonneg_left hBase he]
  unfold transition at hErr ⊢
  by_cases hxy : x = y
  · simp only [hxy, ite_true] at hErr ⊢
    constructor <;> nlinarith only [hLo, hHi, hErr]
  · simp only [ite_eq_right hxy] at hErr ⊢
    constructor <;> nlinarith only [hLo, hHi, hErr]

/-- A rational reference experiment certifies both endpoints of the Bayes sandwich for
the actual scalar experiment when the gains differ by a certified small interval. -/
theorem scalarPosteriorCertificate_of_rat {n : ℕ} (p : Fin (n + 1) → ℚ)
    (hp : ∀ x, 0 ≤ p x) (hpSum : ∑ x, p x = 1)
    {g : ℝ} {g₀ a b : ℚ} {δ e lo hi : ℝ} (hg : g ∈ Set.Icc 0 1)
    (hg₀ : (g₀ : ℝ) ∈ Set.Icc 0 (1 / 2))
    (hδ : 0 ≤ δ) (hδ₁ : 0 < 1 - 2 * δ) (hGain : |g - (g₀ : ℝ)| ≤ δ)
    (he : 0 ≤ e) (hWidth : (1 + 2 * δ) ^ n ≤ (1 - 2 * δ) ^ n + e * (1 - 2 * δ) ^ n)
    (ha : a ≤ ratScalarPosteriorBayesRisk n p g₀)
    (hb : ∀ r, ratScalarPosteriorRisk n p g₀ r ≤ b)
    (hlo : lo ≤ (1 - 2 * δ) ^ n * (a : ℝ))
    (hhi : (1 + 2 * δ) ^ n * ((b : ℝ) + 2 * e) ≤ hi) :
    let d := posteriorMean (fun x => (p x : ℝ)) (scalarMass n g) (scalarTarget n) (fun _ => 1 / 2)
    lo ≤ priorError (fun x => (p x : ℝ)) (scalarMass n g) (scalarTarget n) d ∧
      priorError (fun x => (p x : ℝ)) (scalarMass n g) (scalarTarget n) d ≤ Rn n g ∧
      Rn n g ≤ worstError (scalarMass n g) (scalarTarget n) d ∧
      worstError (scalarMass n g) (scalarTarget n) d ≤ hi := by
  let P := fun r => (p r : ℝ)
  let f : Fin (n + 1) → ℝ := fun _ => 1 / 2
  have hPop : ∀ r, 0 ≤ P r := fun r => Rat.cast_nonneg.mpr (hp r)
  have hPsum : ∑ r, P r = 1 := by
    simp only [P, ← Rat.cast_sum, hpSum, Rat.cast_one]
  have hg₀' : (g₀ : ℝ) ∈ Set.Icc 0 1 := ⟨hg₀.1, hg₀.2.trans (by norm_num)⟩
  have hMass g' (hg' : g' ∈ Set.Icc (0 : ℝ) 1) (r k : Fin (n + 1)) :
      0 ≤ scalarMass n g' r k := countMass_nonneg hg' (representative r) k
  have hBound r k := scalarMass_bounds_of_transition_bounds n hg hg₀' hδ₁.le
    (fun x y => (transition_comparison_of_close_gain hg₀ hδ hGain x y).1)
    (fun x y => (transition_comparison_of_close_gain hg₀ hδ hGain x y).2) r k
  have hBayes : (a : ℝ) ≤ priorError P (scalarMass n (g₀ : ℝ)) (scalarTarget n)
      (posteriorMean P (scalarMass n (g₀ : ℝ)) (scalarTarget n) f) := by
    rw [← cast_ratScalarPosteriorBayesRisk]
    exact Rat.cast_le.mpr ha
  have hWorst r : squaredError (scalarMass n (g₀ : ℝ)) (scalarTarget n)
      (posteriorMean P (scalarMass n (g₀ : ℝ)) (scalarTarget n) f) r ≤ (b : ℝ) := by
    rw [← cast_ratScalarPosteriorRisk]
    exact Rat.cast_le.mpr (hb r)
  obtain ⟨hL, hU⟩ := posteriorCertificate_of_mass_bounds hPop (hMass g hg) (hMass _ hg₀')
    (fun r => countMass_sum _ (representative r)) scalarTarget_mem f
    (fun _ => ⟨by norm_num, by norm_num⟩) (pow_pos hδ₁ _) (by positivity)
    he hWidth (fun r k => (hBound r k).1) (fun r k => (hBound r k).2) hBayes hWorst
  obtain ⟨hSandwichL, hSandwichU⟩ := countMinimax_bayesSandwich n hg hPop hPsum f
  exact ⟨hlo.trans hL, hSandwichL, hSandwichU, worstError_le _ _ _ fun r => (hU r).trans hhi⟩

end Paper.ScalarRisk

