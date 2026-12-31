import V8Math.LastMass

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
variable {n : ℕ} {L : ℝ} {f : Encoder}

theorem scaled_excess (h : LargeLog n L) (hr : f.Rising (delta L))
    (hs : ∀ v ∈ Icc (-1:ℝ) 1, f.meanBit v < bN n L) :
    (f.excess (rareCut n L)).meanBit (start L) ≤ smallLimit n L := by
  have hd := delta_small h
  have hp := h.pos
  have hc : ∀ v ∈ Icc (-1:ℝ) 1, f.meanBit v < rareCut n L/4 := by
    intro v hv
    rw [rareCut,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact hs v hv
  exact excess_bound hr hc
    hp (B_pos h) ⟨hd.1,hd.2.trans (by norm_num)⟩ (delta_window h).1 (by linarith [h.big,hd.2])
    (delta_B h) rfl (start_window h).2.2.2 (rareCut_bounds h) (by positivity : 0 ≤ L/8)
    (baseline_window h hd.1.le (delta_window h).2)
    (eta_slack h).1 (z_mass_final h) (z_error_final h) (z_window h).2.2

theorem sixth_small (h : LargeLog n L) : 1/L^6 ≤ 0.001 := by
  have hp := h.pos
  have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith [h.big] : 10 ≤ L) 6
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem distance_budget (h : LargeLog n L) {m : ℝ} (hm : m ≤ smallLimit n L) :
    n*(4*(slack L^2*((1+slack L)*m+Q (tail L))+Q (tail L))) ≤ 1/2 := by
  have hp := h.pos
  have hn := h.npos
  have ha : n*m ≤ 0.000001*L := by
    rw [smallLimit,le_div_iff₀ hn] at hm
    linarith
  have ht : n*Q (tail L) ≤ 0.001 := (tail_small h).trans (sixth_small h)
  obtain ⟨hl,hu⟩ := slack_range h
  have hb : n*((1+slack L)*m+Q (tail L)) ≤ 0.000003*L := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+slack L by linarith)
    have hh' := mul_le_mul_of_nonneg_right hu hp.le
    linarith only [hh,hh',ht,h.big]
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (slack L))
  rw [show slack L^2*(0.000003*L) = 0.001728 by rw [slack_sq h];field_simp;ring] at hh
  linarith only [hh,ht]

theorem small_guarantee (h : LargeLog n L) (hr : f.Rising (delta L))
    (hs : ∀ v ∈ Icc (-1:ℝ) 1, f.meanBit v < bN n L) :
    f.Blocks n (hZero L^2 + 9/L^3*(1/2) - 8/L^6) := by
  have hp := h.pos
  have hd := start_window h
  have ht := sign_window h
  have hk := spacing_bounds h
  have hh : ∀ v ∈ Icc (-1:ℝ) 1, f.meanBit v < rareCut n L/4 := by
    intro v hv
    rw [rareCut,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact hs v hv
  have h₁ := Encoder.small_excess_bound n (rareCut_bounds h) hh hd.1 hd.2.1 hd.2.2.1
    (show 0 ≤ L/8 by positivity) (baseline_window h (by positivity) le_rfl)
    (hp.le.trans (tail_window h).1) ht.1.le ht.2.2 hk.1.le hk.2.2
    (slack_range h).1 (spacing_tilt h)
  have h₂ := distance_budget h (scaled_excess h hr hs)
  have h₃ : 4*n*(rareCut n L*Q (L/8)+Q (tail L)) ≤ 8/L^6 := by
    change 4*n*(eta n L+Q (tail L)) ≤ _
    rw [show 8/L^6 = 8*(1/L^6) by ring]
    linarith only [eta_small h,tail_small h]
  rw [spacing_sq h] at h₁
  exact h₁.mono (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith only [h₂]) (by positivity))) h₃)

end PrivateBit

end
end V8.RealModel
