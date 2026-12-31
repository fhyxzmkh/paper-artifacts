import V8Math.SignTransport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t ε s L : ℝ} {m N l : ℕ}

theorem sign_pair {S : Type} [MeasurableSpace S] (d : LinearPolicy (Fin N) m S)
    (P : Measure S) [IsProbabilityMeasure P] (θ : ℝ) (hd : d.InBatches l)
    (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) ε) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    HardPair d P (smoothedObservation 1 θ s 0) (smoothedObservation 1 θ s (signTransport t))
      (smoothedObservation 1 θ s (reverseShift (signTransport t))) θ
      (√(1-s^2)*(t*capBiasUnit)) ε (2^28*m*t^2/s^2) := by
  have hh : |t| ≤ ε := (abs_of_pos ht.1).le.trans ht.2
  have hx : t ∈ Ioc (0:ℝ) (1/2) := ⟨ht.1,ht.2.trans he.2⟩
  have hu : ε ≤ 1 := by linarith [he.2]
  exact smooth_pair d P θ hd (signTransport_map hx) (signTransport_meas hx)
    (signSignal_inBand hh hu) (signSignal_mean (hh.trans hu))
    ⟨he.1,hu⟩ (by norm_num) hs (sign_adaptive_cost hx N m l s)

theorem sign_batch_lower (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) ε)
    (hu : m*t^2 ≤ (1:ℝ)/2^32) (N l : ℕ) :
    t^2/8 ≤ batchMinimax N m (l+1) ε := by
  have hcap := mul_le_of_le_one_right ht.1.le biasUnit_bounds.2.2.2
  have hl := mul_pos ht.1 biasUnit_pos
  let u := √(1-(1/2:ℝ)^2)*(t*capBiasUnit)
  have h0 : 0 ≤ u := mul_nonneg (sqrt_nonneg _) hl.le
  have h1 : |u| ≤ 1 := by
    rw [abs_of_nonneg h0]
    have hs : √(1-(1/2:ℝ)^2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    exact (mul_le_of_le_one_left hl.le hs).trans (by linarith [ht.2,he.2])
  have h2 : t^2/4 ≤ u^2 := by
    unfold u
    rw [mul_pow,sq_sqrt (by norm_num),mul_pow]
    linarith [mul_le_mul_of_nonneg_left biasUnit_bounds.1 (sq_nonneg t),sq_nonneg t]
  apply batch_lower
  rintro q ⟨c⟩
  have h := sign_pair q.policy q.seed.law 0 c.inBatches he ht
    (show (1/2:ℝ) ∈ Ioc (0:ℝ) (1/2) by constructor <;> norm_num)
  refine le_trans ?_ (q.pair_lower h h1 (by positivity))
  apply le_trans (show t^2/8 ≤ u^2*(1/2) by linarith)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  norm_num at hu ⊢
  linarith

theorem bounded_batch_lower (he : ε ∈ Ioc (0:ℝ) (1/2)) (hL : 1 ≤ L)
    (hu : m*ε^2 ≤ L) (N l : ℕ) :
    ε^2/(2^35*L) ≤ batchMinimax N m (l+1) ε := by
  have hp : 0 < L := by linarith
  have hx := he.1
  let t := ε/(2^16*√L)
  have ht : t ∈ Ioc (0:ℝ) ε := by
    have h : 1 ≤ √L := Real.one_le_sqrt.mpr hL
    exact ⟨by unfold t;positivity,div_le_self hx.le (by linarith)⟩
  have hs : t^2 = ε^2/(2^32*L) := by
    rw [show t = ε/(2^16*√L) from rfl,div_pow,mul_pow,sq_sqrt hp.le]
    ring
  have hb : m*t^2 ≤ (1:ℝ)/2^32 := by
    rw [hs]
    field_simp
    linarith
  exact le_trans (le_of_eq (by rw [hs];ring)) (sign_batch_lower he ht hb N l)

end
end V8.RealModel
