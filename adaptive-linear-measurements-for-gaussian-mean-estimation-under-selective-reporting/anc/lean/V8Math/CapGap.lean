import V8Math.CapConstants
import V8Math.CapRisk

open Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

/-- The pilot and prior share their leading 1/N term. Only their difference
    is charged to the risk gap. -/
theorem cap_sampling_identity {N : ℝ} (hn : 1000000 ≤ N) (x : ℝ) :
    (1-capSquare x)/(N-48) - capMeanCost x/(N+100) =
      148 * (1-capSquare x)/((N-48)*(N+100)) +
      (128+6.1*capBiasUnit^2)*x^4/(N+100) := by
  have h₁ : 0 < N-48 := by linarith
  have h₂ : 0 < N+100 := by linarith
  unfold capMeanCost
  field_simp
  ring

theorem cap_sampling_loss {x E M N : ℝ}
    (hn : 1000000 ≤ N) (hx : 0 < x) (he : x ≤ E) (hE : E ≤ 0.01)
    (hM : 100 ≤ M) (hs : M ≤ N*x^2) :
    (1-capSquare x)/(N-48) - capMeanCost x/(N+100) ≤
      capScale x * (148/(0.63661977*(M-48*E^2)*M) + 131.88339*E^2/(0.63661977*M)) := by
  have h₁ : 0 < N-48 := by linarith
  have h₂ : 0 < N+100 := by linarith
  have mpos : 0 < M := by linarith
  have q : x^2 ≤ E^2 := by nlinarith
  have t : 0 < M-48*E^2 := by nlinarith
  have p : M-48*E^2 ≤ (N-48)*x^2 := by linarith
  have r : M ≤ (N+100)*x^2 := by nlinarith
  have hole := biasUnit_bounds.1
  have hhi := biasUnit_bounds.2.1
  have denom : 0.63661977*(M-48*E^2)*M ≤ capScale x*((N-48)*(N+100)) := by
    calc
      _ ≤ capBiasUnit^2*((N-48)*x^2)*((N+100)*x^2) :=
        mul_le_mul (mul_le_mul hole p t.le (sq_nonneg _)) r mpos.le
          (by positivity)
      _ = _ := by unfold capScale; ring
  rw [cap_sampling_identity hn, mul_add (capScale x)]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ capSquare x := by unfold capSquare; positivity
    calc
      _ ≤ 148 * (0.63661977*(M-48*E^2)*M) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by linarith only [denom]
  · rw [← mul_div_assoc, div_le_div_iff₀ h₂ (by positivity)]
    have hk : 128 + 6.1*capBiasUnit^2 ≤ 131.88339 := by linarith
    have hterm : 0.63661977*M ≤ capBiasUnit^2*(E^2*(N+100)) := by
      apply mul_le_mul hole _ mpos.le (sq_nonneg _)
      exact r.trans (by rw [mul_comm (N+100)]; exact mul_le_mul_of_nonneg_right q h₂.le)
    calc
      _ ≤ 131.88339*x^4 * (capBiasUnit^2*(E^2*(N+100))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) hterm
          (by positivity) (by positivity)
      _ = _ := by unfold capScale; ring

theorem cap_tail_cost {x : ℝ} (h : 0.001 ≤ x) :
    (1:ℝ)/10^18 ≤ capScale x * 0.000001571 := by
  have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.001) h 4
  have hm := mul_le_mul biasUnit_bounds.1 hq (by positivity) (sq_nonneg capBiasUnit)
  unfold capScale
  linarith only [hm]

theorem cap_cross_cost {x E M r : ℝ} (hx : 0 < x) (he : x ≤ E)
    (hr : 0 < r) (hrM : r ≤ √M) :
    capCrossCost x M ≤ 16*1.13*E/(0.79788456*r) := by
  unfold capCrossCost
  exact div_le_div₀ (by linarith) (by linarith) (by positivity)
    (mul_le_mul biasUnit_bounds.2.2.1 hrM hr.le biasUnit_pos.le)

/-- The exact algebraic comparison in Appendix C. No floating-point
    arithmetic, and the claim holds on the entire two-parameter region. -/
theorem cap_uniform_gap {N x E M g : ℝ} {p : ℕ} (h : CapRange p E M g)
    (hn : 0 ≤ N) (hx : 0.001 ≤ x) (he : x ≤ E) (hs : M ≤ N*x^2) :
    g * capScale x < capL p N x M - capU N x := by
  have hp : 0 < x := by linarith
  obtain ⟨_,hE,hM,_⟩ := capRange_conditions h
  obtain ⟨r,hr,hrM,hm⟩ := cap_margin_root h
  have pos := capScale_pos hp
  have hsub := cap_sampling_loss (cap_enough_reports h hn hx he hs) hp he hE hM hs
  have hcross := mul_le_mul_of_nonneg_left (cap_cross_cost hp he hr hrM) pos.le
  have hquad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) pos.le
  have hexc : capSquare x * capExcess p x ≤ capScale x * (capExcess p E / E^2) := by
    have hsq : 0 ≤ capSquare x := by unfold capSquare; positivity
    apply (mul_le_mul_of_nonneg_left (cap_excess_bound p hp he) hsq).trans
    unfold capSquare capScale
    exact le_of_eq (by ring)
  have htail := cap_tail_cost hx
  have hstrict := mul_lt_mul_of_pos_right hm pos
  unfold rationalMargin at hstrict
  unfold capU capL
  linarith only [hsub,hcross,hquad,hexc,htail,hstrict]

end
end V8.RealModel
