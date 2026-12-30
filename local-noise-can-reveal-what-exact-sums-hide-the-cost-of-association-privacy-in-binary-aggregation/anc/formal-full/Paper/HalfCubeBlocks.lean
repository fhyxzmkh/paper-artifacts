import Paper.HalfCube

open Filter Topology

set_option autoImplicit false

namespace Paper

def halfCubeFirstBlock (T : ℕ) : Finset (Fin T) :=
  Finset.univ.map (Fin.castLEEmb (show (T + 1) / 2 ≤ T by omega))

def halfCubeSecondBlock (T : ℕ) : Finset (Fin T) :=
  Finset.univ \ halfCubeFirstBlock T

theorem halfCubeFirstBlock_card (T : ℕ) :
    (halfCubeFirstBlock T).card = (T + 1) / 2 := by
  simp [halfCubeFirstBlock]

theorem halfCubeSecondBlock_card (T : ℕ) :
    (halfCubeSecondBlock T).card = T / 2 := by
  unfold halfCubeSecondBlock
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, halfCubeFirstBlock_card]
  omega

theorem halfCubeSecondBlock_card_odd (T : ℕ) (hT : Odd T) :
    (halfCubeSecondBlock T).card = (T - 1) / 2 := by
  rw [halfCubeSecondBlock_card]
  obtain ⟨m, hm⟩ := hT
  omega

theorem halfCubeBlocks_disjoint (T : ℕ) :
    Disjoint (halfCubeFirstBlock T) (halfCubeSecondBlock T) :=
  Finset.disjoint_left.2 fun _ hi hj => (Finset.mem_sdiff.1 hj).2 hi

theorem halfCubeBlocks_card_pos {T : ℕ} (hT : 3 ≤ T) :
    0 < (halfCubeFirstBlock T).card ∧ 0 < (halfCubeSecondBlock T).card := by
  rw [halfCubeFirstBlock_card, halfCubeSecondBlock_card]
  omega

theorem halfCubeBlocks_ratio_tendsto {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
    (hOdd : ∀ j, Odd (T j)) :
    Tendsto (fun j => ((halfCubeFirstBlock (T j)).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun j => ((halfCubeSecondBlock (T j)).card : ℝ) / (T j : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hReal : Tendsto (fun j => (T j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have hInv := tendsto_inv_atTop_zero.comp hReal
  have h1 (j : ℕ) :
      ((halfCubeFirstBlock (T j)).card : ℝ) / (T j : ℝ) = 1 / 2 + (T j : ℝ)⁻¹ / 2 := by
    have hTo : 0 < T j := by
      obtain ⟨k, hk⟩ := hOdd j
      omega
    have hTr : (T j : ℝ) ≠ 0 := by exact_mod_cast hTo.ne'
    have hN : 2 * (halfCubeFirstBlock (T j)).card = T j + 1 := by
      rw [halfCubeFirstBlock_card]
      obtain ⟨k, hk⟩ := hOdd j
      omega
    have hR : (2 : ℝ) * ((halfCubeFirstBlock (T j)).card : ℝ) = (T j : ℝ) + 1 := by
      exact_mod_cast hN
    field_simp
    linarith
  have h2 (j : ℕ) :
      ((halfCubeSecondBlock (T j)).card : ℝ) / (T j : ℝ) = 1 / 2 - (T j : ℝ)⁻¹ / 2 := by
    have hTo : 0 < T j := by
      obtain ⟨k, hk⟩ := hOdd j
      omega
    have hTr : (T j : ℝ) ≠ 0 := by exact_mod_cast hTo.ne'
    have hN : 2 * (halfCubeSecondBlock (T j)).card + 1 = T j := by
      rw [halfCubeSecondBlock_card]
      obtain ⟨k, hk⟩ := hOdd j
      omega
    have hR : (2 : ℝ) * ((halfCubeSecondBlock (T j)).card : ℝ) + 1 = (T j : ℝ) := by
      exact_mod_cast hN
    field_simp
    linarith
  have hi : Tendsto (fun j => (T j : ℝ)⁻¹ / (2 : ℝ)) atTop (𝓝 0) := by
    simpa using hInv.div_const (2 : ℝ)
  constructor
  · simp only [h1]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hi
  · simp only [h2]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hi

end Paper
