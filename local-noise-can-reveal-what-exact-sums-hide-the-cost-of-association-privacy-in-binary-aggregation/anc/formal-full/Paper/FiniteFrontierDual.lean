import Paper.FiniteFrontierCertificate
import Paper.LayerDegree

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Paper

private def ratLayerCoefficient (T k j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j + 1), (-2 : ℚ)^i * (k.choose i : ℚ) * ((T - i).choose (j - i) : ℚ)

private theorem cast_ratLayerCoefficient {T k : ℕ} (hk : k ≤ T) (j : ℕ) :
    (ratLayerCoefficient T k j : ℝ) = (layerPolynomial T k).coeff j := by
  rw [layerPolynomial_coeff_expanded hk]
  simp [ratLayerCoefficient, Rat.cast_sum]

private def secondMomentDual (T : ℕ) (g u v : ℚ) (i : Fin (T + 1)) : ℚ :=
  (T.choose i.val : ℚ) *
    (u * (ratLayerCoefficient T i.val 1 / (T.choose 1 : ℚ) - g) +
      v * (ratLayerCoefficient T i.val 2 / (T.choose 2 : ℚ) - g^2))

private theorem cast_secondMomentDual {T : ℕ} (g u v : ℚ) (i : Fin (T + 1)) :
    (secondMomentDual T g u v i : ℝ) =
      (T.choose i.val : ℝ) *
        ((u : ℝ) * ((layerPolynomial T i.val).coeff 1 / (T.choose 1 : ℝ) - (g : ℝ)) +
          (v : ℝ) * ((layerPolynomial T i.val).coeff 2 / (T.choose 2 : ℝ) - (g : ℝ)^2)) := by
  simp [secondMomentDual, cast_ratLayerCoefficient (Nat.le_of_lt_succ i.isLt)]

private theorem ratCast_min (a b : ℚ) : (↑(min a b) : ℝ) = min (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (Rat.cast_le.mpr h)]
  · have h' := (le_of_lt (lt_of_not_ge h))
    rw [min_eq_right h', min_eq_right (Rat.cast_le.mpr h')]

private theorem representative_layerIndex {T : ℕ} (i : Fin (T + 1)) :
    layerIndex (fun t => !(ScalarRisk.representative i t)) = i := by
  apply Fin.ext
  change (Finset.univ.filter fun t : Fin T => (!ScalarRisk.representative i t) = false).card = i.val
  have hi (t : Fin T) : (!ScalarRisk.representative i t) = false ↔ ScalarRisk.representative i t = true :=
    by cases ScalarRisk.representative i t <;> decide
  simp only [hi]
  exact congrArg Fin.val (ScalarRisk.bitCount_representative i)

/-- A strictly positive rational dual bound excludes a finite, private second-order mask. -/
private theorem secondOrder_infeasible_of_dual {T : ℕ} (hT : 2 ≤ T) {g u v R : ℚ}
    (hRatio : Real.exp 4 ≤ (R : ℝ))
    (hSep : 0 < ∑ i : Fin (T+1), min (secondMomentDual T g u v i) (R * secondMomentDual T g u v i)) :
    ¬ FiniteFrontierCertificate T 2 (g : ℝ) := by
  rintro ⟨q, hSymm, hPriv, -, hMom⟩
  obtain ⟨f,hf,hf₁,hfEq⟩ := q.exists_layerDensity hSymm
  let q₀ := layerMask f hf hf₁
  have hWeights (y : Row T) : q₀.weight y = q.weight y := by
    have hEq := (layerMask_density f hf hf₁ y).trans (hfEq y).symm
    unfold MaskLaw.density at hEq
    exact mul_left_cancel₀ (show (Fintype.card (Row T) : ℝ) ≠ 0 by rw [cube_card]; positivity) hEq
  have hMom₀ (I : Finset (Fin T)) (hI : I.card ≤ 2) : q₀.moment I = (g : ℝ)^I.card := by
    unfold MaskLaw.moment
    simp_rw [hWeights]
    exact hMom I hI
  have hsys := (layerMask_moments_iff_system f hf hf₁ (g : ℝ)).1 hMom₀
  let c (i : Fin (T + 1)) : ℝ := secondMomentDual T g u v i
  have hCentered (j : ℕ) (hj : j ≤ 2) :
      ∑ i : Fin (T + 1), (T.choose i.val : ℝ) * f i *
        ((layerPolynomial T i.val).coeff j / (T.choose j : ℝ) - (g : ℝ)^j) = 0 := by
    have hPos : (T.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hj.trans hT)).ne'
    simp only [mul_sub, ← mul_div_assoc, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hM := hsys j hj
    simp only [← mul_assoc] at hM
    rw [hM, hf₁]
    field_simp
    ring
  have hZero : ∑ i, f i * c i = 0 := by
    have he (i : Fin (T+1)) :
        f i * c i =
          (u : ℝ) * ((T.choose i.val : ℝ) * f i *
            ((layerPolynomial T i.val).coeff 1 / (T.choose 1 : ℝ) - (g : ℝ)^1)) +
          (v : ℝ) * ((T.choose i.val : ℝ) * f i *
            ((layerPolynomial T i.val).coeff 2 / (T.choose 2 : ℝ) - (g : ℝ)^2)) := by
      dsimp only [c]
      rw [cast_secondMomentDual]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hCentered 1 (by decide),
      hCentered 2 (by decide), mul_zero, add_zero]
  have hBound (i j : Fin (T+1)) : f i ≤ Real.exp 4 * f j := by
    let y : Row T := fun t => !(ScalarRisk.representative i t)
    let z : Row T := fun t => !(ScalarRisk.representative j t)
    have hy : q.density y = f i := (hfEq y).trans (congrArg f (representative_layerIndex i))
    have hz : q.density z = f j := (hfEq z).trans (congrArg f (representative_layerIndex j))
    rw [← hy, ← hz, MaskLaw.density, MaskLaw.density, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((q.channel_pureLDP_iff 4).1 hPriv y z) (Nat.cast_nonneg _)
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (T+1))) f Finset.univ_nonempty
  let a := f z
  have ha₀ : 0 < a := by
    apply lt_of_le_of_ne (hf z)
    intro h
    have hAll (i : Fin (T+1)) : f i = 0 := le_antisymm
      (by simpa only [← show (0 : ℝ) = f z from h, mul_zero] using hBound i z) (hf i)
    have hpos : 0 < (2 : ℝ)^T := by positivity
    simp only [hAll, mul_zero, Finset.sum_const_zero] at hf₁
    exact hpos.ne' hf₁.symm
  have hl (i : Fin (T+1)) : a ≤ f i := hz i (Finset.mem_univ _)
  have hu (i : Fin (T+1)) : f i ≤ (R : ℝ) * a :=
    (hBound i z).trans (mul_le_mul_of_nonneg_right hRatio ha₀.le)
  have hSep' : 0 < ∑ i, min (c i) ((R : ℝ) * c i) := by
    have hCast : (0 : ℝ) < ((∑ i : Fin (T+1),
        min (secondMomentDual T g u v i) (R * secondMomentDual T g u v i) : ℚ) : ℝ) := by exact_mod_cast hSep
    simpa only [c, Rat.cast_sum, ratCast_min, Rat.cast_mul] using hCast
  have hLower (i : Fin (T + 1)) : a * min (c i) ((R : ℝ) * c i) ≤ f i * c i := by
    by_cases hi : 0 ≤ c i
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ha₀.le).trans
        (mul_le_mul_of_nonneg_right (hl i) hi)
    · calc
        _ ≤ a * ((R : ℝ) * c i) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha₀.le
        _ = ((R : ℝ) * a) * c i := by ring
        _ ≤ _ := mul_le_mul_of_nonpos_right (hu i) (le_of_not_ge hi)
  have habs : a * (∑ i, min (c i) ((R : ℝ) * c i)) ≤ 0 := by
    rw [Finset.mul_sum, ← hZero]
    exact Finset.sum_le_sum fun i _ => hLower i
  exact (mul_pos ha₀ hSep').not_ge habs

/-- The exact decimal parsed as the frozen T=16 order-two gain is above the private frontier.
This is a contradiction certificate for that decimal at the exact budget, including any
exchangeable mask satisfying the original two moment equalities. -/
theorem frontier_frozen_pair_16_infeasible :
    ¬ FiniteFrontierCertificate 16 2 (14757333507031873 / 40000000000000000) := by
  let g : ℚ := 14757333507031873 / 40000000000000000
  let u : ℚ := -132821379560661015641307067797674131456 / 953023352602904294110671370335319803
  let v : ℚ := -5089085210610934743040000000000000000 / 317674450867634764703557123445106601
  let R : ℚ := 5459815003314425 / 10^14
  have hg : (g : ℝ) = 14757333507031873 / 40000000000000000 := by norm_num [g]
  rw [← hg]
  refine secondOrder_infeasible_of_dual (T := 16) (g := g) (u := u) (v := v) (R := R) (by decide)
    (frontier_expFour_upper.trans ?_) ?_
  · norm_num [R]
  · decide +kernel

end Paper

