import Paper.HalfCubeTableNumeric

open Filter Topology

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def halfCubeTableAccuracy (q : MaskLaw T) (m : ℕ) (V W : Finset (Fin T)) : ℝ :=
  let p := releaseMass q.channel (blockPopulationA m T)
  let q' := releaseMass q.channel (blockPopulationB m W)
  let f := halfCubeTieRandomizedTest V W
  max (equalPriorAccuracy p q' f) (equalPriorAccuracy q' p f)

theorem tendsto_halfCubeTableAccuracy_joint {T m : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hm : Tendsto m atTop atTop)
    (hOdd : ∀ j, Odd (T j)) (t : ∀ j, Fin (T j)) {ε : ℝ} (hε : 0 < ε)
    (V W : ∀ j, Finset (Fin (T j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun j => halfCubeTableAccuracy (halfCubeMask hε.le (hOdd j)) (m j) (V j) (W j))
      atTop (𝓝 (1 / 2 + Real.arcsin (halfCubeLimitCorrelation ε) / Real.pi)) := by
  have ha := tendsto_halfCubeBlockAdvantage hT hm hOdd t hε.le V W hVW hV hW hVlimit hWlimit
  let c := 2 / Real.pi * Real.arcsin (halfCubeLimitCorrelation ε)
  have hc : 0 < c := by
    unfold c
    rw [halfCubeLimitCorrelation_closed_form ε hε.le]
    exact halfCubeLimitLeakage_pos hε
  have hh := (continuous_abs.tendsto c).comp ha
  rw [abs_of_pos hc] at hh
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hh)
  have hLim : (1 / 2 : ℝ) + (1 / 2) * c = 1 / 2 + Real.arcsin (halfCubeLimitCorrelation ε) / Real.pi := by
    unfold c
    ring
  rw [hLim] at h
  refine h.congr fun j => ?_
  exact (blockPopulation_tieRandomizedAccuracy_eq (halfCubeMask hε.le (hOdd j)) (m j) (hVW j)).symm

theorem halfCubeTableAccuracy_limitRounding_budgetFour {T m : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hm : Tendsto m atTop atTop)
    (hOdd : ∀ j, Odd (T j)) (t : ∀ j, Fin (T j))
    (V W : ∀ j, Finset (Fin (T j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2))) :
    let x := 1 / 2 + Real.arcsin (halfCubeLimitCorrelation 4) / Real.pi
    x ∈ Set.Ioo 0.63795 0.63805 ∧
    Tendsto (fun j => halfCubeTableAccuracy (halfCubeMask (by norm_num : (0 : ℝ) ≤ 4) (hOdd j))
      (m j) (V j) (W j)) atTop (𝓝 x) :=
  ⟨halfCubeTable_limitAccuracy_budgetFour,
    tendsto_halfCubeTableAccuracy_joint hT hm hOdd t (by norm_num) V W hVW hV hW hVlimit hWlimit⟩

end Paper
