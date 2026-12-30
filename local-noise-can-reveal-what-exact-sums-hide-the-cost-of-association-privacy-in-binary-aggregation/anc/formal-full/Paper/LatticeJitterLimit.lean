import Paper.LatticeUniformInversion
import Paper.LatticeJitterDensity
import Paper.LatticeDensityLimit

set_option autoImplicit false

namespace Paper

open MeasureTheory Filter
open scoped Topology

noncomputable def independentSignJitterDensity (n : ℕ) (m : Fin n → ℝ) :=
  latticeJitterDensity (fun y : Fin n → Bool => ∏ i, signedBitWeight (m i) (y i))
    (fun y => ((binaryCount y).val : ℤ)) (signLatticeOrigin n m) (signLatticeSpacing n)

theorem independentSignJitterDensity_integrable {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) :
    Integrable (independentSignJitterDensity n m) :=
  latticeJitterDensity_integrable _ _ _ _ (signLatticeSpacing_pos hn)

theorem independentSignJitterDensity_nonneg {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) (z : ℝ) :
    0 ≤ independentSignJitterDensity n m z := by
  apply latticeJitterDensity_nonneg _ _ _ _ (signLatticeSpacing_pos hn)
  intro y
  apply Finset.prod_nonneg
  intro i _
  have H := abs_le.mp (hm i)
  cases y i <;> simp [signedBitWeight,sign] <;> linarith only [H.1,H.2]

theorem independentSignJitterDensity_integral {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) :
    ∫ z, independentSignJitterDensity n m z = 1 := by
  rw [independentSignJitterDensity, latticeJitterDensity_integral _ _ _ _ (signLatticeSpacing_pos hn),
    ← Fintype.prod_sum (fun i y => signedBitWeight (m i) y)]
  have H (i : Fin n) : ∑ y : Bool, signedBitWeight (m i) y = 1 := by
    rw [Fintype.sum_bool]
    simp [signedBitWeight,sign]
    ring
  simp only [H,Finset.prod_const_one]

theorem independentSignJitterDensity_pointwise {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) (z : ℝ) :
    Tendsto (fun j => independentSignJitterDensity (n j) (m j) z) atTop
      (𝓝 (standardNormalDensity z)) := by
  let a (j : ℕ) := signLatticeOrigin (n j) (m j)
  let d (j : ℕ) := signLatticeSpacing (n j)
  let k (j : ℕ) := latticeRound (a j) (d j) z
  let c (j : ℕ) := a j + d j*(k j : ℝ)
  have hd : Tendsto d atTop (𝓝 0) := by
    unfold d signLatticeSpacing
    exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).const_div_atTop 2
  have hCell : Tendsto c atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hD : Tendsto (fun j => d j/2) atTop (𝓝 0) := by simpa only [zero_div] using hd.div_const 2
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hD
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    rw [Real.dist_eq]
    exact latticeRound_center_dist_le (signLatticeSpacing_pos hj)
  have hNormal : Tendsto (fun j => standardNormalDensity (c j)) atTop (𝓝 (standardNormalDensity z)) :=
    (continuous_standardNormalDensity.tendsto z).comp hCell
  have ht := signLocalError_tendsto_zero m u hn hu hM
  have hlo := hNormal.sub ht
  have hhi := hNormal.add ht
  simp only [sub_zero,add_zero] at hlo hhi
  have hbound : ∀ᶠ j in atTop,
      |independentSignJitterDensity (n j) (m j) z - standardNormalDensity (c j)| ≤
        signLocalError (n j) (m j) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    rw [independentSignJitterDensity, latticeJitterDensity_eq_mass _ _ _ _ (signLatticeSpacing_pos hj)]
    exact independentSignLattice_uniform_error hj (m j) (k j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbound] with j hj
    linarith only [(abs_le.mp hj).1]
  · filter_upwards [hbound] with j hj
    linarith only [(abs_le.mp hj).2]

theorem independentSignJitterDensity_L1_tendsto_zero {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) :
    Tendsto (fun j => ∫ z, |independentSignJitterDensity (n j) (m j) z - standardNormalDensity z|)
      atTop (𝓝 0) := by
  have he := hn.eventually (eventually_gt_atTop 0)
  refine tendsto_integral_abs_sub_of_tendsto_ae_of_normalized volume _ _
    (he.mono fun j hj => independentSignJitterDensity_integrable hj (m j))
    integrable_standardNormalDensity ?_ ?_ ?_
    (ae_of_all _ (independentSignJitterDensity_pointwise m u hn hu hM))
  · filter_upwards [he,hu.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj huj
    exact ae_of_all _ (independentSignJitterDensity_nonneg hj (m j) fun i => (hM j i).trans huj.le)
  · exact ae_of_all _ fun z => by unfold standardNormalDensity; positivity
  · filter_upwards [he] with j hj
    rw [independentSignJitterDensity_integral hj, integral_standardNormalDensity]

end Paper
