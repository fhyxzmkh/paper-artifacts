import Paper.BaselineClip

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

theorem baselineClippedMask_density_eq {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (u : Row T) :
    (baselineClippedMask hε hμ).density u =
      baselineClippedDensity ε μ u / uniformMean (baselineClippedDensity ε μ : Row T → ℝ) := by
  rw [MaskLaw.density, baselineClippedMask_weight, uniformMean, div_div_eq_mul_div]
  ring

theorem baselineClippedMask_TV {ε ℓ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    let μ := baselineGain ε T ℓ
    let hμ := baseline_gain_bounds hε hT hℓ
    let q : MaskLaw T := baselineClippedMask hε.le ⟨hμ.1.le, hμ.2.trans_lt (by norm_num)⟩
    let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.1.le, hμ.2.trans (by norm_num)⟩)
    TV q.weight p.weight ≤ 2*Real.exp (-3*ℓ) := by
  dsimp only
  let μ := baselineGain ε T ℓ
  obtain ⟨hμ₀, hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  have hμ : 0 ≤ μ ∧ μ < 1 := ⟨hμ₀.le,hμ₁.trans_lt (by norm_num)⟩
  let q : MaskLaw T := baselineClippedMask hε.le hμ
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.1,hμ.2.le⟩)
  let N : ℝ := Fintype.card (Row T)
  have hN : 0 < N := by
    change 0 < (Fintype.card (Row T) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  let a (u : Row T) := baselineClippedDensity ε μ u / N
  have ha (u : Row T) : 0 < a u := div_pos
    ((baselineClipLower_pos ε hμ).trans_le (baselineClippedDensity_bounds hε.le hμ u).1) hN
  have hm : 0 < ∑ u, a u := Finset.sum_pos (fun u _ => ha u) ⟨fun _ => true, Finset.mem_univ _⟩
  have hq (u : Row T) : q.weight u = a u / ∑ v, a v := by
    rw [baselineClippedMask_weight]
    unfold a
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hN.ne']
  have hp (u : Row T) : flatProductDensity μ u / N = p.weight u := by
    rw [flatProductDensity_eq_productMask μ ⟨hμ.1,hμ.2.le⟩]
    change (N * p.weight u) / N = _
    exact mul_div_cancel_left₀ _ hN.ne'
  change TV q.weight p.weight ≤ _
  rw [show q.weight = fun u => a u / ∑ v, a v from funext hq]
  refine (TV_normalized_le_L1 p.weight a p.mass (fun u => (ha u).le) hm).trans ?_
  have he (u : Row T) : |a u - p.weight u| =
      |baselineClippedDensity ε μ u - flatProductDensity μ u| / N := by
    rw [← hp, show a u = _ from rfl, ← sub_div, abs_div, abs_of_pos hN]
  simp only [he, ← Finset.sum_div]
  exact baselineClippedDensity_L1 hε hT hℓ

theorem MaskLaw.gain_abs_sub_le_rowTV (q p : MaskLaw T) (t : Fin T) :
    |q.gain t - p.gain t| ≤ 2 * TV q.weight p.weight := by
  unfold MaskLaw.gain TV
  rw [← Finset.sum_sub_distrib, show 2 * ((∑ u, |q.weight u - p.weight u|) / 2) =
    ∑ u, |q.weight u - p.weight u| by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← sub_mul, abs_mul]
  cases u t <;> simp [sign]

theorem baselineClippedMask_invariant {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1) :
    (baselineClippedMask hε hμ : MaskLaw T).PermutationInvariant := by
  intro e u
  have he : rowSignSumOn Finset.univ (reindexMaskRow e u) = rowSignSumOn Finset.univ u :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [baselineClippedMask_weight, baselineClippedMask_weight, baselineClippedDensity,
    baselineClippedDensity, flatProductDensity_eq_exp hμ, flatProductDensity_eq_exp hμ, he]

theorem baselineClippedMask_gain_eq {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (s t : Fin T) :
    (baselineClippedMask hε hμ : MaskLaw T).gain s = (baselineClippedMask hε hμ).gain t := by
  simpa only [MaskLaw.moment, walshChar_singleton, MaskLaw.gain] using
    (MaskLaw.moment_eq_of_card_eq (baselineClippedMask_invariant (T := T) hε hμ)
      (show ({s} : Finset (Fin T)).card = ({t} : Finset (Fin T)).card by simp))

theorem baselineClippedMask_gain_pos {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (ha : 0 < Real.artanh μ) (t : Fin T) :
    0 < (baselineClippedMask hε.le hμ : MaskLaw T).gain t := by
  classical
  let q : MaskLaw T := baselineClippedMask hε.le hμ
  let S : Row T → ℝ := rowSignSumOn Finset.univ
  let M : ℝ := ∑ u : Row T, baselineClippedDensity ε μ u
  have hM : 0 < M := Finset.sum_pos (fun u _ =>
    (baselineClipLower_pos ε hμ).trans_le (baselineClippedDensity_bounds hε.le hμ u).1)
    ⟨fun _ => true, Finset.mem_univ _⟩
  have hmono (u v : Row T) (h : S u ≤ S v) : q.weight u ≤ q.weight v := by
    rw [baselineClippedMask_weight, baselineClippedMask_weight]
    apply div_le_div_of_nonneg_right _ hM.le
    unfold baselineClippedDensity
    rw [flatProductDensity_eq_exp hμ, flatProductDensity_eq_exp hμ]
    exact min_le_min_left _ (max_le_max_left _
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha.le))
        (baselineCenter_pos hμ).le))
  let e : Equiv.Perm (Row T) := (show Function.Involutive (fun (u : Row T) j => !(u j)) by
    intro u
    funext j
    simp).toPerm _
  have hflip (u : Row T) : S (e u) = -S u := by
    unfold S rowSignSumOn
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change sign (!(u j)) = -sign (u j)
    cases u j <;> norm_num [sign]
  have hv (u : Row T) : 0 ≤ (q.weight u - q.weight (e u)) * S u := by
    by_cases hu : 0 ≤ S u
    · exact mul_nonneg (sub_nonneg.mpr (hmono _ _ (by rw [hflip]; linarith))) hu
    · have hh : S u ≤ 0 := le_of_not_ge hu
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono _ _ (by rw [hflip]; linarith))) hh
  let uTop : Row T := fun _ => true
  have hSTop : S uTop = T := by simp [S, rowSignSumOn, uTop, sign]
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt)
  have hSBottom : S (e uTop) = -(T : ℝ) := by rw [hflip, hSTop]
  have hcenter : 0 < baselineCenter μ T := baselineCenter_pos hμ
  have hFTop : baselineCenter μ T < flatProductDensity μ uTop := by
    rw [flatProductDensity_eq_exp hμ]
    change baselineCenter μ T < baselineCenter μ T * Real.exp (Real.artanh μ * S uTop)
    rw [hSTop]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (mul_pos ha hT₀)) hcenter
  have hFBottom : flatProductDensity μ (e uTop) < baselineCenter μ T := by
    rw [flatProductDensity_eq_exp hμ]
    change baselineCenter μ T * Real.exp (Real.artanh μ * S (e uTop)) < baselineCenter μ T
    rw [hSBottom]
    have hh : Real.exp (Real.artanh μ * -(T : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha (neg_neg_of_pos hT₀))
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hcenter
  have hGTop : baselineCenter μ T < baselineClippedDensity ε μ uTop := by
    apply lt_min _ (hFTop.trans_le (le_max_right _ _))
    unfold baselineClipUpper
    have hh := Real.one_lt_exp_iff.mpr (show 0 < ε/2 by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hcenter
  have hGBottom : baselineClippedDensity ε μ (e uTop) < baselineCenter μ T := by
    refine (min_le_right _ _).trans_lt (max_lt ?_ hFBottom)
    unfold baselineClipLower
    have hh := Real.exp_lt_one_iff.mpr (show -ε/2 < 0 by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hcenter
  have hweight : q.weight (e uTop) < q.weight uTop := by
    rw [baselineClippedMask_weight, baselineClippedMask_weight]
    exact div_lt_div_of_pos_right (hGBottom.trans hGTop) hM
  have hvTop : 0 < (q.weight uTop - q.weight (e uTop)) * S uTop :=
    mul_pos (sub_pos.mpr hweight) (by rw [hSTop]; exact hT₀)
  have hsum : 0 < ∑ u : Row T, (q.weight u - q.weight (e u)) * S u :=
    Finset.sum_pos' (fun u _ => hv u) ⟨uTop, Finset.mem_univ _, hvTop⟩
  have hswap : ∑ u : Row T, q.weight (e u) * S u = -(∑ u, q.weight u * S u) := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv e
    intro u
    rw [hflip, mul_neg, neg_neg]
  simp only [sub_mul, Finset.sum_sub_distrib, hswap] at hsum
  have hsum' : 0 < ∑ u : Row T, q.weight u * S u := by linarith
  have heq : ∑ u : Row T, q.weight u * S u = (T : ℝ) * q.gain t := by
    unfold S rowSignSumOn
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ j, q.gain j = _
    rw [show (∑ j, q.gain j) = ∑ _ : Fin T, q.gain t from
      Finset.sum_congr rfl (fun j _ => baselineClippedMask_gain_eq hε.le hμ j t)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [heq] at hsum'
  exact pos_of_mul_pos_right hsum' hT₀.le

theorem baselineClippedMask_calibrated {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (ha : 0 < Real.artanh μ) (t : Fin T) :
    let q : MaskLaw T := baselineClippedMask hε.le hμ
    Calibrated q.channel (fun _ => q.gain t) := by
  dsimp only
  exact ((baselineClippedMask hε.le hμ : MaskLaw T).channel_calibrated_iff _).2
    (fun j => ⟨baselineClippedMask_gain_pos hε hμ ha t, baselineClippedMask_gain_eq hε.le hμ j t⟩)

end Paper

