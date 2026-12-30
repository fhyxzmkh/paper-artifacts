import Paper.HalfCubeFixedCorrelation
import Paper.HalfCubeNormalForm

open Filter Topology

set_option autoImplicit false

namespace Paper

theorem tendsto_halfCubeFixedCorrelation {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
    (hOdd : ∀ j, Odd (T j)) (t : ∀ j, Fin (T j)) {ε : ℝ} (hε : 0 < ε)
    (V W : ∀ j, Finset (Fin (T j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun j => halfCubeFixedCorrelation hε.le (hOdd j) (t j) (V j) (W j))
      atTop (𝓝 (halfCubeLimitCorrelation ε)) := by
  let τ := halfCubeKappa ε ^ 2 / Real.pi
  let g := fun j => (halfCubeMask hε.le (hOdd j)).gain (t j)
  let a := fun j => 1 - ((V j).card : ℝ) * g j ^ 2
  let b := fun j => 1 - ((W j).card : ℝ) * g j ^ 2
  let c := fun j => Real.sqrt ((V j).card : ℝ) * Real.sqrt ((W j).card : ℝ) * g j ^ 2
  let moment := fun (u v : ℝ) j => ∑ x, halfCubePairWeight hε.le (hOdd j) x *
    normalizedBlockPairProjection (V j) (W j) u v x ^ 2
  have hMoment (u v : ℝ) :
      Tendsto (moment u v) atTop (𝓝 ((1 - τ) * (u ^ 2 + v ^ 2) - 2 * τ * u * v)) :=
    tendsto_halfCubePair_projection_second hT hOdd t hε.le V W hVW hV hW hVlimit hWlimit u v
  have hM (u v : ℝ) (j : ℕ) :
      moment u v j = u ^ 2 * a j + v ^ 2 * b j - 2 * u * v * c j :=
    halfCubePair_projection_second hε.le (hOdd j) (t j) (hVW j) (hV j) (hW j) u v
  have ha : Tendsto a atTop (𝓝 (1 - τ)) := by
    have haEq : moment 1 0 = a := by
      funext j
      rw [hM]
      ring
    have hh := hMoment 1 0
    rw [haEq] at hh
    simpa using hh
  have hb : Tendsto b atTop (𝓝 (1 - τ)) := by
    have hbEq : moment 0 1 = b := by
      funext j
      rw [hM]
      ring
    have hh := hMoment 0 1
    rw [hbEq] at hh
    simpa using hh
  have hc : Tendsto c atTop (𝓝 τ) := by
    have hh := ((ha.add hb).sub (hMoment 1 1)).div_const 2
    have hLim : ((1 - τ) + (1 - τ) - ((1 - τ) * ((1 : ℝ)^2 + (1 : ℝ)^2) -
      2 * τ * 1 * 1)) / 2 = τ := by ring
    rw [hLim] at hh
    refine hh.congr fun j => ?_
    rw [hM]
    ring
  have hκ0 := halfCubeKappa_nonneg hε.le
  have hκ1 := halfCubeKappa_lt_one ε
  have hκ2 : halfCubeKappa ε ^ 2 < Real.pi := by
    nlinarith [Real.pi_gt_three, mul_nonneg hκ0 (sub_nonneg.mpr hκ1.le)]
  have hd : 0 < 1 - τ := sub_pos.mpr ((div_lt_iff₀ Real.pi_pos).2 (by simpa using hκ2))
  have hs := ((Real.continuous_sqrt.tendsto _).comp ha).mul ((Real.continuous_sqrt.tendsto _).comp hb)
  have hden : Real.sqrt (1 - τ) * Real.sqrt (1 - τ) = 1 - τ := by
    rw [← pow_two, Real.sq_sqrt hd.le]
  rw [hden] at hs
  exact hc.div hs hd.ne'

end Paper
