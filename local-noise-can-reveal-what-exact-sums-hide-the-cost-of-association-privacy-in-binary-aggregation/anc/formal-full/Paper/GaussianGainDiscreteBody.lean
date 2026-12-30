import Paper.WalshLevelGaussian
import Paper.DiscreteHermiteWeight

open Filter MeasureTheory Set

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private theorem layer_fiber_card (i : Fin (T + 1)) :
    (Finset.univ.filter (fun u : Row T => layerIndex u = i)).card = T.choose i.val := by
  classical
  have h := sum_by_layers (T := T) (fun l => if l = i then (1 : ℝ) else 0)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h' : (∑ l : Fin (T+1), (T.choose l.val : ℝ) * (if l = i then 1 else 0)) =
      (T.choose i.val : ℝ) := by simp [mul_ite]
  rw [h'] at h
  exact_mod_cast h

private theorem sum_layer_fiber_mul (f : Row T → ℝ) (g : Fin (T+1) → ℝ) :
    (∑ i, (∑ u ∈ Finset.univ.filter (fun u : Row T => layerIndex u = i), f u) * g i) =
      ∑ u, f u * g (layerIndex u) := by
  classical
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private noncomputable def meanMaskLayerDensity (q : MaskLaw T) (i : Fin (T+1)) : ℝ :=
  (∑ u ∈ Finset.univ.filter (fun u : Row T => layerIndex u = i), q.density u) / (T.choose i.val : ℝ)

private theorem meanMaskLayerDensity_mem_of_range (q : MaskLaw T) (i : Fin (T+1)) {a b : ℝ}
    (hq : ∀ u, q.density u ∈ Icc a b) : meanMaskLayerDensity q i ∈ Icc a b := by
  let K := (Finset.univ : Finset (Row T)).filter (fun u => layerIndex u = i)
  have hc : 0 < (T.choose i.val : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i.val ≤ T)
  have hl := Finset.sum_le_sum (s := K) (fun u _ => (hq u).1)
  have hu := Finset.sum_le_sum (s := K) (fun u _ => (hq u).2)
  have hK : K.card = T.choose i.val := layer_fiber_card i
  simp only [Finset.sum_const, hK, nsmul_eq_mul] at hl hu
  refine ⟨(le_div_iff₀ hc).2 ?_, (div_le_iff₀ hc).2 ?_⟩
  · simpa [mul_comm a] using hl
  · simpa [mul_comm b] using hu

private theorem meanMaskLayerDensity_weighted_sum (q : MaskLaw T) (a : ℝ) (g : Fin (T+1) → ℝ) :
    (∑ i, (T.choose i.val : ℝ) * (meanMaskLayerDensity q i / a * g i)) =
      (Fintype.card (Row T) : ℝ) / a * ∑ u, q.weight u * g (layerIndex u) := by
  calc
    _ = ∑ i, ((∑ u ∈ Finset.univ.filter (fun u : Row T => layerIndex u = i), q.density u) * g i) / a := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : (T.choose i.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : i.val ≤ T)).ne'
      dsimp only [meanMaskLayerDensity]
      field_simp
    _ = (∑ u, q.density u * g (layerIndex u)) / a := by rw [← Finset.sum_div, sum_layer_fiber_mul]
    _ = _ := by
      simp only [MaskLaw.density, mul_assoc, ← Finset.mul_sum, mul_div_assoc, div_mul_eq_mul_div]

theorem averagedMask_density_exists_min_limit_bounds (Q : Channel T) {ε : ℝ}
    (hp : PureLDP Q ε) :
    ∃ a ∈ Icc (1 / Real.exp ε) 1,
      ∀ u, (averagedMask Q).density u ∈ Icc a (Real.exp ε * a) := by
  let q := averagedMask Q
  obtain ⟨p,_,hpmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Row T)) q.density Finset.univ_nonempty
  let a := q.density p
  have ha₁ : a ≤ 1 := by
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hpmin u (Finset.mem_univ u))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, MaskLaw.density, ← Finset.mul_sum,
      q.mass, mul_one] at hle
    apply (mul_le_mul_iff_of_pos_left (show 0 < (Fintype.card (Row T) : ℝ) by rw [cube_card]; positivity)).1
    simpa only [a, MaskLaw.density, mul_one] using hle
  refine ⟨a, ⟨(averagedMask_density_bounds Q ε hp p).1, ha₁⟩, fun u => ⟨hpmin u (Finset.mem_univ u), ?_⟩⟩
  unfold a q MaskLaw.density
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (averagedMask_weight_ratio Q ε hp u p) (Nat.cast_nonneg _)

theorem averagedMask_expected_walshLevel_mem_discreteBody (Q : Channel T) {ε : ℝ} (hp : PureLDP Q ε)
    (k : ℕ) :
    (fun j : Fin k => ∑ u, (averagedMask Q).weight u * normalizedWalshLevel (j.val+1) u) ∈
      discreteHermiteMomentBody T k (Real.exp ε) := by
  let q := averagedMask Q
  obtain ⟨a, ha, hρ⟩ := averagedMask_density_exists_min_limit_bounds Q hp
  have ha₀ : 0 < a := (div_pos zero_lt_one (Real.exp_pos ε)).trans_le ha.1
  let w := fun i => meanMaskLayerDensity q i / a
  have hw (i : Fin (T+1)) : w i ∈ Icc 1 (Real.exp ε) := by
    have hi := meanMaskLayerDensity_mem_of_range q i hρ
    exact ⟨(le_div_iff₀ ha₀).2 (by simpa [one_mul] using hi.1), (div_le_iff₀ ha₀).2 hi.2⟩
  refine (mem_discreteHermiteMomentBody_iff _).2 ⟨w, hw, ?_⟩
  intro j
  unfold weightedDiscreteHermite
  dsimp only [w]
  have hDen := meanMaskLayerDensity_weighted_sum q a (fun _ => 1)
  simp only [mul_one, q.mass] at hDen
  have hNum := meanMaskLayerDensity_weighted_sum q a (discreteHermiteLayer T (j.val+1))
  rw [hNum, hDen]
  have hD : (Fintype.card (Row T) : ℝ)/a ≠ 0 := by rw [cube_card]; positivity
  rw [mul_div_cancel_left₀ _ hD]
  apply Finset.sum_congr rfl
  intro u _
  rw [discreteHermiteLayer, layerPolynomial_coeff_eq_walshSum, normalizedWalshLevel, walshLevelSum]
  ring

end Paper
