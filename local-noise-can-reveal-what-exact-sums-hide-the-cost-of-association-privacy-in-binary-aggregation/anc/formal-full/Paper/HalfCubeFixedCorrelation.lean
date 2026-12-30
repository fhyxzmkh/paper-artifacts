import Paper.HalfCubeFixedWeak

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem halfCubeMask_scaledGain_sq_lt_one {ε : ℝ} (hε : 0 < ε) (hT : Odd T) (t : Fin T) :
    (T : ℝ) * (halfCubeMask hε.le hT).gain t ^ 2 < 1 := by
  let g := (halfCubeMask hε.le hT).gain t
  have hg : 0 < g :=
    ((MaskLaw.channel_calibrated_iff _ _).1 (halfCubeMask_calibrated hε hT) t).1
  have hTr : 0 < (T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have hS : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTr
  have hb : g * Real.sqrt (T : ℝ) < 1 :=
    ((le_div_iff₀ hS).1 (halfCubeMask_gain_le hε.le hT t)).trans_lt (halfCubeKappa_lt_one ε)
  have h0 : 0 ≤ g * Real.sqrt (T : ℝ) := (mul_pos hg hS).le
  have hsq : (g * Real.sqrt (T : ℝ)) ^ 2 < 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hb.le)]
  rw [mul_pow, Real.sq_sqrt hTr.le, mul_comm] at hsq
  exact hsq

noncomputable def halfCubeFixedCorrelation {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V W : Finset (Fin T)) : ℝ :=
  let g := (halfCubeMask hε hT).gain t
  Real.sqrt (V.card : ℝ) * Real.sqrt (W.card : ℝ) * g ^ 2 /
    (Real.sqrt (1 - (V.card : ℝ) * g ^ 2) * Real.sqrt (1 - (W.card : ℝ) * g ^ 2))

theorem halfCubeFixedCorrelation_bounds {ε : ℝ} (hε : 0 < ε) (hT : Odd T) (t : Fin T)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    0 < halfCubeFixedCorrelation hε.le hT t V W ∧
      halfCubeFixedCorrelation hε.le hT t V W < 1 := by
  let g := (halfCubeMask hε.le hT).gain t
  let v : ℝ := V.card
  let w : ℝ := W.card
  have hg : 0 < g :=
    ((MaskLaw.channel_calibrated_iff _ _).1 (halfCubeMask_calibrated hε hT) t).1
  have hgT : (T : ℝ) * g ^ 2 < 1 := halfCubeMask_scaledGain_sq_lt_one hε hT t
  have hv : 0 < v := by
    change 0 < (V.card : ℝ)
    exact_mod_cast hV
  have hw : 0 < w := by
    change 0 < (W.card : ℝ)
    exact_mod_cast hW
  have hcards : V.card + W.card ≤ T := by
    rw [← Finset.card_union_of_disjoint hVW]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (V ∪ W)
  have hcards' : v + w ≤ (T : ℝ) := by
    change (V.card : ℝ) + (W.card : ℝ) ≤ (T : ℝ)
    exact_mod_cast hcards
  have hVW' := mul_le_mul_of_nonneg_right hcards' (sq_nonneg g)
  have hv' : 0 < 1 - v * g ^ 2 := by
    nlinarith [mul_nonneg hw.le (sq_nonneg g)]
  have hw' : 0 < 1 - w * g ^ 2 := by
    nlinarith [mul_nonneg hv.le (sq_nonneg g)]
  let x := Real.sqrt v * Real.sqrt w * g ^ 2
  let y := Real.sqrt (1 - v * g ^ 2) * Real.sqrt (1 - w * g ^ 2)
  have hx : 0 < x :=
    mul_pos (mul_pos (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 hw)) (pow_pos hg _)
  have hy : 0 < y := mul_pos (Real.sqrt_pos.2 hv') (Real.sqrt_pos.2 hw')
  have hdet : 0 < y ^ 2 - x ^ 2 := by
    have hx' : x ^ 2 = v * w * g ^ 4 := by
      unfold x
      rw [mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hw.le]
      ring
    have hy' : y ^ 2 = (1 - v * g ^ 2) * (1 - w * g ^ 2) := by
      unfold y
      rw [mul_pow, Real.sq_sqrt hv'.le, Real.sq_sqrt hw'.le]
    rw [hx', hy']
    linarith only [show (1 - v * g ^ 2) * (1 - w * g ^ 2) - v * w * g ^ 4 =
      1 - (v + w) * g ^ 2 by ring, hgT, hVW']
  change 0 < x / y ∧ x / y < 1
  refine ⟨div_pos hx hy, (div_lt_one hy).2 ?_⟩
  by_contra! h
  nlinarith only [hdet, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + y by positivity)]

end Paper
