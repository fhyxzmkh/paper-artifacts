import Paper.HalfCubePair
import Paper.HalfCubeGain

open Filter Topology

set_option autoImplicit false

namespace Paper

private theorem oddNat_pos {T : ℕ} (hT : Odd T) : 0 < T := by
  obtain ⟨m, hm⟩ := hT
  omega

theorem tendsto_halfCubePair_projection_second {D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hOdd : ∀ j, Odd (D j)) (t : ∀ j, Fin (D j)) {ε : ℝ} (hε : 0 ≤ ε)
    (V W : ∀ j, Finset (Fin (D j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2)))
    (a b : ℝ) :
    Tendsto (fun j => ∑ x, halfCubePairWeight hε (hOdd j) x *
      normalizedBlockPairProjection (V j) (W j) a b x ^ 2) atTop
      (𝓝 ((1 - halfCubeKappa ε ^ 2 / Real.pi) * (a ^ 2 + b ^ 2) -
        2 * (halfCubeKappa ε ^ 2 / Real.pi) * a * b)) := by
  let γ := fun j => (halfCubeMask hε (hOdd j)).gain (t j)
  let τ := halfCubeKappa ε ^ 2 / Real.pi
  have hg : Tendsto (fun j => (D j : ℝ) * γ j ^ 2) atTop (𝓝 (2 * τ)) := by
    have hh := (tendsto_halfCubeMask_normalizedGain_odd hD hOdd t hε).pow 2
    have hconst : (halfCubeKappa ε * Real.sqrt (2 / Real.pi)) ^ 2 = 2 * τ := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
      unfold τ
      ring
    rw [hconst] at hh
    refine hh.congr fun j => ?_
    change (Real.sqrt (D j : ℝ) * γ j) ^ 2 = (D j : ℝ) * γ j ^ 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hVD : Tendsto (fun j => ((V j).card : ℝ) * γ j ^ 2) atTop (𝓝 τ) := by
    convert (hVlimit.mul hg).congr (fun j => ?_) using 1
    · ring
    · have hd : (D j : ℝ) ≠ 0 := by exact_mod_cast (oddNat_pos (hOdd j)).ne'
      field_simp
  have hWD : Tendsto (fun j => ((W j).card : ℝ) * γ j ^ 2) atTop (𝓝 τ) := by
    convert (hWlimit.mul hg).congr (fun j => ?_) using 1
    · ring
    · have hd : (D j : ℝ) ≠ 0 := by exact_mod_cast (oddNat_pos (hOdd j)).ne'
      field_simp
  have hCross : Tendsto (fun j => Real.sqrt ((V j).card : ℝ) * Real.sqrt ((W j).card : ℝ) *
      γ j ^ 2) atTop (𝓝 τ) := by
    have hV' := (Real.continuous_sqrt.tendsto (1 / 2)).comp hVlimit
    have hW' := (Real.continuous_sqrt.tendsto (1 / 2)).comp hWlimit
    convert ((hV'.mul hW').mul hg).congr (fun j => ?_) using 1
    · rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    · dsimp [Function.comp_def]
      have hd : 0 < (D j : ℝ) := by exact_mod_cast oddNat_pos (hOdd j)
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
        div_mul_div_comm, ← pow_two, Real.sq_sqrt hd.le]
      field_simp
  have hv := (tendsto_const_nhds (x := 1)).sub hVD
  have hw := (tendsto_const_nhds (x := 1)).sub hWD
  have hr := (((tendsto_const_nhds (x := a ^ 2)).mul hv).add
    ((tendsto_const_nhds (x := b ^ 2)).mul hw)).sub
    ((tendsto_const_nhds (x := 2 * a * b)).mul hCross)
  convert hr.congr (fun j => ?_) using 1
  · unfold τ
    ring
  · rw [halfCubePair_projection_second hε (hOdd j) (t j) (hVW j) (hV j) (hW j)]
end Paper
