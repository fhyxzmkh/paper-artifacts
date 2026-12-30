import Paper.IrregularScore
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Topology

set_option autoImplicit false

namespace Paper

private theorem posteriorVarianceBound_pos {ε : ℝ} (hε : 0 < ε) : 0 < posteriorVarianceBound ε :=
  div_pos (pow_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hε)) 2) (by positivity)

private theorem scaled_jointRisk_local_prior_lower {n T : ℕ} (Q : Channel T)
    {ε : ℝ} (hQ : PureLDP Q ε) (hn : 0 < n) (hT : 0 < T)
    {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ) :
    ((posteriorVarianceBound ε / (1 - a) + Real.pi ^ 2 * ((T : ℝ) / n) / a ^ 2)⁻¹ -
      (1 + ρ⁻¹) / (T : ℝ)) / (4 * (1 + ρ)) ≤ ((n : ℝ) / T) * jointRisk n Q := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have ha'' : 0 < 1 - a := sub_pos.2 ha'
  let B := posteriorVarianceBound ε / (1 - a) + Real.pi ^ 2 * ((T : ℝ) / n) / a ^ 2
  have hB : 0 < B := by
    unfold B posteriorVarianceBound
    positivity
  have hden : (n : ℝ) * posteriorVarianceBound ε / ((T : ℝ) * (1 - a)) + Real.pi ^ 2 / a ^ 2 =
      ((n : ℝ) / T) * B := by
    dsimp [B]
    field_simp
  have he : ((n : ℝ) / T) *
      ((((n : ℝ) * posteriorVarianceBound ε / ((T : ℝ) * (1 - a)) + Real.pi ^ 2 / a ^ 2)⁻¹ -
        (1 + ρ⁻¹) / (n : ℝ)) / (4 * (1 + ρ))) =
      (B⁻¹ - (1 + ρ⁻¹) / (T : ℝ)) / (4 * (1 + ρ)) := by
    rw [hden, mul_inv_rev]
    field_simp [hB.ne']
  rw [← he]
  exact mul_le_mul_of_nonneg_left (jointRisk_local_prior_lower Q hQ hn hT ha ha' hρ)
    (div_nonneg hn'.le hT'.le)

/-- Every constant below the A.4 bound is an eventual lower bound in the high-information regime. -/
theorem jointRisk_eventually_scaled_lower_of_pureLDP {n T : ℕ → ℕ} (Q : ∀ j, Channel (T j))
    {ε : ℝ} (hε : 0 < ε) (hQ : ∀ j, PureLDP (Q j) ε)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (fun j => (T j : ℝ) / (n j : ℝ)) atTop (𝓝 0)) :
    ∀ r : ℝ, r < 1 / (4 * posteriorVarianceBound ε) →
      ∀ᶠ j in atTop, r ≤ ((n j : ℝ) / T j) * jointRisk (n j) (Q j) := by
  let C := posteriorVarianceBound ε
  let z := fun j => (T j : ℝ) / n j
  let s := fun j => Real.sqrt (z j)
  let a := fun j => Real.sqrt (s j)
  let ρ := fun j => Real.sqrt ((T j : ℝ)⁻¹)
  let b := fun j => ((C / (1 - a j) + Real.pi ^ 2 * s j)⁻¹ -
    ((T j : ℝ)⁻¹ + ρ j)) / (4 * (1 + ρ j))
  have hC : 0 < C := posteriorVarianceBound_pos hε
  have hs : Tendsto s atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ z) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hRatio
  have ha : Tendsto a atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ s) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs
  have hTreal : Tendsto (fun j => (T j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have hTinv : Tendsto (fun j => ((T j : ℝ)⁻¹)) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTreal
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ (fun j => ((T j : ℝ)⁻¹))) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hTinv
  have hb : Tendsto b atTop (𝓝 (1 / (4 * C))) := by
    have hd : Tendsto (fun j => C / (1 - a j) + Real.pi ^ 2 * s j) atTop (𝓝 C) := by
      simpa only [sub_zero, div_one, mul_zero, add_zero, Pi.div_apply] using
        ((tendsto_const_nhds (x := C)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub ha)
          (by norm_num)).add ((tendsto_const_nhds (x := Real.pi ^ 2)).mul hs)
    have htop := (hd.inv₀ hC.ne').sub (hTinv.add hρ)
    have hbot := (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hρ)
    have he : C⁻¹ / 4 = 1 / (4 * C) := by rw [one_div, mul_inv_rev, div_eq_mul_inv]
    have hv := htop.div hbot (by norm_num)
    change Tendsto b atTop (𝓝 ((C⁻¹ - (0 + 0)) / (4 * (1 + 0)))) at hv
    simpa only [add_zero, sub_zero, mul_one, he] using hv
  intro r hr
  have hsmall : ∀ᶠ j in atTop, a j < 1 := ha.eventually (gt_mem_nhds (by norm_num))
  have hnpos : ∀ᶠ j in atTop, 0 < n j := hn.eventually (eventually_gt_atTop 0)
  have hTpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually (eventually_gt_atTop 0)
  filter_upwards [hb.eventually (lt_mem_nhds hr), hsmall, hnpos, hTpos] with j hj haj hnj htj
  have hzpos : 0 < z j := div_pos (by exact_mod_cast htj) (by exact_mod_cast hnj)
  have hspos : 0 < s j := Real.sqrt_pos.2 hzpos
  have hapos : 0 < a j := Real.sqrt_pos.2 hspos
  have hρpos : 0 < ρ j := Real.sqrt_pos.2 (inv_pos.2 (by exact_mod_cast htj))
  have ha₂ : a j ^ 2 = s j := Real.sq_sqrt hspos.le
  have hs₂ : s j ^ 2 = z j := Real.sq_sqrt hzpos.le
  have hrepl : Real.pi ^ 2 * ((T j : ℝ) / n j) / a j ^ 2 = Real.pi ^ 2 * s j := by
    change Real.pi ^ 2 * z j / a j ^ 2 = _
    rw [ha₂, ← hs₂]
    field_simp
  have hTjreal : 0 < (T j : ℝ) := by exact_mod_cast htj
  have hw : (1 + (ρ j)⁻¹) / (T j : ℝ) = ((T j : ℝ)⁻¹ + ρ j) := by
    dsimp [ρ]
    rw [Real.sqrt_inv, inv_inv, add_div, one_div]
    congr 1
    rw [← one_div]
    apply (div_eq_div_iff hTjreal.ne' (Real.sqrt_pos.2 hTjreal).ne').2
    simpa only [one_mul, pow_two] using Real.sq_sqrt hTjreal.le
  apply hj.le.trans
  dsimp [b, C]
  rw [← hrepl, ← hw]
  exact scaled_jointRisk_local_prior_lower (Q j) (hQ j) hnj htj hapos haj hρpos

theorem jointRisk_liminf_scaled_lower_of_pureLDP {n T : ℕ → ℕ} (Q : ∀ j, Channel (T j))
    {ε : ℝ} (hε : 0 < ε) (hQ : ∀ j, PureLDP (Q j) ε)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (fun j => (T j : ℝ) / (n j : ℝ)) atTop (𝓝 0)) :
    ((1 / (4 * posteriorVarianceBound ε) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ) / T j) * jointRisk (n j) (Q j) : ℝ) : EReal)) atTop := by
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨r, hwr, hr⟩ := exists_between hw
  have hcoe : ((r.toReal : ℝ) : EReal) = r :=
    EReal.coe_toReal (ne_of_lt (hr.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwr))
  have hr' : r.toReal < 1 / (4 * posteriorVarianceBound ε) := by
    rw [← hcoe] at hr
    exact EReal.coe_lt_coe_iff.1 hr
  filter_upwards [jointRisk_eventually_scaled_lower_of_pureLDP Q hε hQ hn hT hRatio _ hr'] with j hj
  apply hwr.trans_le
  rw [← hcoe]
  exact EReal.coe_le_coe_iff.2 hj

end Paper
