import V8Math.LocalPrivateGaussianTable
import V8Math.Mills

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace V8.RealModel.WorstOpening
noncomputable section

def radius : ℝ := 0.407

def envelopeSite (c : ℝ) : ℝ := c / 2 + log 2 / c

def envelopeGap (c : ℝ) : ℝ :=
  Q (c - envelopeSite c) / 2 + Q (envelopeSite c) -
    (3/2) * (Q (c-radius) + Q (c+radius))

theorem phi_even (x : ℝ) : phi (-x) = phi x := by simp [phi_eq]

theorem phi_shift {c s : ℝ} (h : log 3 < 2*c*s) :
    3 * phi (s+c) < phi (s-c) := by
  have he : phi (s-c) = exp (2*c*s) * phi (s+c) := by
    rw [phi_eq, phi_eq, mul_left_comm, ← exp_add]
    congr 2
    ring
  rw [he, ← exp_log (by norm_num : (0:ℝ)<3)]
  exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) (phi_pos _)

theorem phi_shift_at_radius {c s : ℝ} (hc : 1.35 ≤ c) (hs : radius ≤ s) :
    3 * phi (s+c) < phi (s-c) := by
  apply phi_shift
  have h := mul_le_mul hc hs (by norm_num [radius]) (by linarith)
  unfold radius at h
  linarith only [Real.log_three_lt_d9,h]

private theorem envelope_peak_balance {c : ℝ} (hc : 0 < c) :
    phi (envelopeSite c) = phi (c-envelopeSite c)/2 := by
  have he : (envelopeSite c)^2/2 - (c-envelopeSite c)^2/2 = log 2 := by
    unfold envelopeSite
    field_simp [hc.ne']
    ring
  calc
    phi (envelopeSite c) = exp (-log 2)*phi (c-envelopeSite c) := by
      rw [phi_eq,phi_eq,mul_left_comm,← exp_add]
      congr 2
      linarith only [he]
    _ = _ := by rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2)]; ring

theorem envelope_max {c : ℝ} (hc : 0 < c) (v : ℝ) :
    Q (c-envelopeSite c)/2 + Q (envelopeSite c) ≤ Q (c-v)/2 + Q v := by
  let E := fun y ↦ Q (c-y)/2 + Q y
  have hd (y : ℝ) : HasDerivAt E (phi (c-y)/2-phi y) y := by
    have h := (((dQ (c-y)).comp y ((hasDerivAt_id' y).const_sub c)).div_const 2).add (dQ y)
    convert h using 1
    · funext z
      rfl
    · ring
  have hsign (y : ℝ) : phi y = exp (c*(envelopeSite c-y))*phi (c-y)/2 := by
    have he : -(y^2)/2 = c*(envelopeSite c-y) - (c-y)^2/2 - log 2 := by
      unfold envelopeSite
      field_simp [hc.ne']
      ring
    have he' : c*(envelopeSite c-y)-(c-y)^2/2 = c*(envelopeSite c-y)+ (-(c-y)^2/2) := by ring
    rw [phi_eq,phi_eq,he,exp_sub,exp_log (by norm_num : (0:ℝ)<2),he',exp_add]
    ring
  change E (envelopeSite c) ≤ E v
  rcases lt_trichotomy v (envelopeSite c) with hv|rfl|hv
  · obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope E (fun y ↦ phi (c-y)/2-phi y) hv
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    have hExp : 1 < exp (c*(envelopeSite c-y)) := one_lt_exp_iff.mpr (mul_pos hc (sub_pos.mpr hy.2))
    have hneg : phi (c-y)/2 - phi y < 0 := by
      rw [hsign y]
      nlinarith only [mul_pos (sub_pos.mpr hExp) (phi_pos (c-y))]
    rw [he] at hneg
    have h := (div_lt_iff₀ (sub_pos.mpr hv)).mp hneg
    linarith only [h]
  · rfl
  · obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope E (fun y ↦ phi (c-y)/2-phi y) hv
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    have hExp : exp (c*(envelopeSite c-y)) < 1 :=
      exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hc (sub_neg.mpr hy.1))
    have hpos : 0 < phi (c-y)/2 - phi y := by
      rw [hsign y]
      nlinarith only [mul_pos (sub_pos.mpr hExp) (phi_pos (c-y))]
    rw [he] at hpos
    have h := (lt_div_iff₀ (sub_pos.mpr hv)).mp hpos
    linarith only [h]

private def envelopeSiteSlope (c : ℝ) := 1/2-log 2/c^2

private theorem dEnvelopeSite {c : ℝ} (hc : 0 < c) :
    HasDerivAt envelopeSite (envelopeSiteSlope c) c := by
  have h := ((hasDerivAt_id' c).div_const 2).add
    ((hasDerivAt_const c (log 2)).div (hasDerivAt_id' c) hc.ne')
  convert h using 1
  · funext y
    rfl
  · unfold envelopeSiteSlope
    norm_num
    ring

private theorem envelope_site_slope_lt {c : ℝ} (hc : 0 < c) :
    envelopeSite c * envelopeSiteSlope c < c/4 := by
  have he : envelopeSite c * envelopeSiteSlope c = c/4-(log 2)^2/c^3 := by
    unfold envelopeSite envelopeSiteSlope
    field_simp [hc.ne']
    ring
  rw [he]
  have h := div_pos (sq_pos_of_pos (log_pos (by norm_num : (1:ℝ)<2))) (pow_pos hc 3)
  linarith only [h]

private theorem dEnvelopeGap {c : ℝ} (hc : 0 < c) :
    HasDerivAt envelopeGap ((3/2)*(phi (c-radius)+phi (c+radius))-phi (envelopeSite c)) c := by
  have hd := dEnvelopeSite hc
  have hleft := ((dQ (c-envelopeSite c)).comp c ((hasDerivAt_id' c).sub hd)).div_const 2
  have hright := (dQ (envelopeSite c)).comp c hd
  have hminus := (dQ (c-radius)).comp c ((hasDerivAt_id' c).sub_const radius)
  have hplus := (dQ (c+radius)).comp c ((hasDerivAt_id' c).add_const radius)
  convert (hleft.add hright).sub ((hminus.add hplus).const_mul (3/2)) using 1
  · funext y
    rfl
  · have hb : phi (c-envelopeSite c) = 2*phi (envelopeSite c) := by
      linarith only [envelope_peak_balance hc]
    rw [hb]
    ring

private def envelopeDerivNorm (c : ℝ) :=
  (3/2) * (exp (((envelopeSite c)^2-(c-radius)^2)/2) +
    exp (((envelopeSite c)^2-(c+radius)^2)/2)) - 1

private theorem envelope_deriv_eq (c : ℝ) :
    (3/2)*(phi (c-radius)+phi (c+radius))-phi (envelopeSite c) =
    phi (envelopeSite c)*envelopeDerivNorm c := by
  have he (y : ℝ) : phi y = phi (envelopeSite c)*exp (((envelopeSite c)^2-y^2)/2) := by
    rw [phi_eq,phi_eq,mul_assoc,←exp_add]
    congr 2
    ring
  unfold envelopeDerivNorm
  rw [he (c-radius),he (c+radius)]
  ring

private theorem envelope_derivNorm_anti : StrictAntiOn envelopeDerivNorm (Ici 1.35) := by
  have hb (s : ℝ) (hs : -radius ≤ s) :
      StrictAntiOn (fun c ↦ ((envelopeSite c)^2-(c+s)^2)/2) (Ici 1.35) := by
    have hd (c : ℝ) (hc : c ∈ Ici (1.35:ℝ)) :
        HasDerivAt (fun c ↦ ((envelopeSite c)^2-(c+s)^2)/2)
          (envelopeSite c*envelopeSiteSlope c-(c+s)) c := by
      have hc' : 0 < c := (show (0:ℝ)<1.35 by norm_num).trans_le hc
      have h := (((dEnvelopeSite hc').pow 2).sub (((hasDerivAt_id' c).add_const s).pow 2)).div_const 2
      convert h using 1
      ring
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
      (fun c hc ↦ (hd c hc).continuousAt.continuousWithinAt)
    · intro c hc
      exact (hd c (interior_subset hc)).hasDerivWithinAt
    intro c hc
    have hz : c ∈ Ici (1.35:ℝ) := interior_subset hc
    have hz' : (1.35:ℝ) ≤ c := hz
    have h := envelope_site_slope_lt ((show (0:ℝ)<1.35 by norm_num).trans_le hz)
    unfold radius at hs
    linarith only [h,hz',hs]
  intro x hx y hy hxy
  have hL := exp_lt_exp.mpr (hb (-radius) le_rfl hx hy hxy)
  have hR := exp_lt_exp.mpr (hb radius (by norm_num [radius]) hx hy hxy)
  unfold envelopeDerivNorm
  simp only [sub_eq_add_neg] at hL hR ⊢
  linarith only [hL,hR]

private theorem grid_tail_bounds {i : ℕ} {q : ℚ} (hi : i < 547) (hq : LocalRisk.tableTail i = q) :
    (q:ℝ)-1/10^10 < Q ((i:ℝ)/200) ∧ Q ((i:ℝ)/200) < (q:ℝ)+1/10^10 := by
  have h := LocalRisk.private_gridBox hi
  rw [hq] at h
  exact h.2.2

private theorem envelope_gap_start : 0 < envelopeGap 1.35 := by
  have hT₁ : envelopeSite 1.35 < 1.19 := by
    have hL : log 2 / (1.35:ℝ) < 0.515 :=
      (div_lt_iff₀ (by norm_num)).mpr (by linarith only [Real.log_two_lt_d9])
    unfold envelopeSite
    linarith only [hL]
  have hT₂ : (1.35:ℝ)-envelopeSite 1.35 < 0.165 := by
    have hL : (0.51:ℝ) < log 2 / 1.35 :=
      (lt_div_iff₀ (by norm_num)).mpr (by linarith only [Real.log_two_gt_d9])
    unfold envelopeSite
    linarith only [hL]
  have hL := (grid_tail_bounds (i:=33) (q:=0.4344719910281) (by decide) (by decide +kernel)).1
  have hR := (grid_tail_bounds (i:=238) (q:=0.1170231960231) (by decide) (by decide +kernel)).1
  have hd := (grid_tail_bounds (i:=188) (q:=0.1736087803386) (by decide) (by decide +kernel)).2
  have hu := (grid_tail_bounds (i:=351) (q:=0.0396296538791) (by decide) (by decide +kernel)).2
  push_cast at hL hR hd hu
  norm_num at hL hR hd hu
  have h₁ := Q_anti hT₁
  have h₂ := Q_anti hT₂
  have h₃ := Q_anti (show (0.94:ℝ)<1.35-radius by norm_num [radius])
  have h₄ := Q_anti (show (1.755:ℝ)<1.35+radius by norm_num [radius])
  unfold envelopeGap
  norm_num [radius] at hL hR hd hu h₁ h₂ h₃ h₄ ⊢
  linarith only [hL,hR,hd,hu,h₁,h₂,h₃,h₄]

private theorem envelope_gap_tendsto : Tendsto envelopeGap atTop (𝓝 0) := by
  have hlin : ∀ᶠ c : ℝ in atTop, c/4 ≤ c-envelopeSite c := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with c hc
    unfold envelopeSite
    have h := (div_le_iff₀ (by linarith : 0<c)).mpr
      (show log 2 ≤ (c/4)*c by nlinarith only [Real.log_two_lt_d9, mul_nonneg (sub_nonneg.mpr hc) (show 0≤c+2 by linarith)])
    linarith only [h]
  have hsite : ∀ᶠ c : ℝ in atTop, c/4 ≤ envelopeSite c := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with c hc
    unfold envelopeSite
    have h := div_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (show 0≤c by linarith)
    linarith only [h,hc]
  have hquarter : Tendsto (fun c : ℝ ↦ c/4) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hQ₁ := Q_limit.comp (tendsto_atTop_mono' atTop hlin hquarter)
  have hQ₂ := Q_limit.comp (tendsto_atTop_mono' atTop hsite hquarter)
  have hQ₃ := Q_limit.comp (tendsto_atTop_add_const_right atTop (-radius) tendsto_id)
  have hQ₄ := Q_limit.comp (tendsto_atTop_add_const_right atTop radius tendsto_id)
  change Tendsto (fun c ↦ Q (c-envelopeSite c)/2+Q (envelopeSite c) -
    (3/2)*(Q (c-radius)+Q (c+radius))) atTop (𝓝 0)
  simpa [sub_eq_add_neg] using
    ((hQ₁.div_const 2).add hQ₂).sub ((hQ₃.add hQ₄).const_mul (3/2))

theorem envelope_gap_pos {c : ℝ} (hc : 1.35 ≤ c) : 0 < envelopeGap c := by
  by_contra! h
  have hc' : (1.35:ℝ)<c := lt_of_le_of_ne hc (fun he ↦
    (not_le_of_gt envelope_gap_start) (he.symm ▸ h))
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope envelopeGap
    (fun c ↦ (3/2)*(phi (c-radius)+phi (c+radius))-phi (envelopeSite c)) hc'
    (fun x hx ↦ (dEnvelopeGap (show 0<x by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx ↦ dEnvelopeGap (show 0<x by linarith [hx.1]))
  rw [envelope_deriv_eq] at he
  have hs : (envelopeGap c-envelopeGap 1.35)/(c-1.35) < 0 :=
    div_neg_of_neg_of_pos (by linarith only [h,envelope_gap_start]) (sub_pos.mpr hc')
  have hn : envelopeDerivNorm u < 0 :=
    Left.neg_of_mul_neg_right (he.trans_lt hs) (phi_pos (envelopeSite u)).le
  have hanti : StrictAntiOn envelopeGap (Ici c) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    · intro x hx
      exact (dEnvelopeGap (show 0<x by linarith [show c≤x from hx])).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : c ≤ x := interior_subset hx
      exact (dEnvelopeGap (show 0<x by linarith)).hasDerivWithinAt
    · intro x hx
      have hx' : c ≤ x := interior_subset hx
      rw [envelope_deriv_eq]
      exact mul_neg_of_pos_of_neg (phi_pos (envelopeSite x))
        ((envelope_derivNorm_anti hu.1.le (hc.trans hx') (hu.2.trans_le hx')).trans hn)
  have hC : envelopeGap (c+1) < 0 :=
    (hanti (mem_Ici.mpr le_rfl) (by show c≤c+1; linarith) (by linarith)).trans_le h
  have hlim : 0 ≤ envelopeGap (c+1) :=
    le_of_tendsto envelope_gap_tendsto (by
      filter_upwards [eventually_ge_atTop (c+1)] with x hx
      exact hanti.antitoneOn (by show c≤c+1; linarith) (by show c≤x; linarith) hx)
  exact (not_le_of_gt hC) hlim

theorem envelope_comparison {c : ℝ} (hc : 1.35 ≤ c) (v : ℝ) :
    (3/2)*(Q (c-radius)+Q (c+radius)) < Q (c-v)/2+Q v :=
  (sub_pos.mp (envelope_gap_pos hc)).trans_le (envelope_max (by linarith) v)

end
end V8.RealModel.WorstOpening
