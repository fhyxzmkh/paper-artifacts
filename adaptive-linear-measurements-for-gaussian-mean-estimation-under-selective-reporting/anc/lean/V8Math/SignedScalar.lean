import V8Math.LikelihoodBound
import V8Math.SignedPair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_halfRest_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    gNorm (halfRest t) ≤ 0.7*t^3 := by
  have h0 := mul_pos ht halfUnit_pos
  have hu : t*halfUnit ≤ 0.01 := by nlinarith [halfUnit_bound]
  have h := gNorm_sub (shiftGap_lp (t*halfUnit)) ((tailGap_lp (t*halfUnit)).const_mul t)
  rw [gNorm_mul,abs_of_pos ht] at h
  refine h.trans ((add_le_add (small_shift_gap h0 hu)
    (mul_le_mul_of_nonneg_left (tailGap_bound h0 hu) ht.le)).trans ?_)
  have hi : 0.41*halfUnit^3+3.53/2*halfUnit^2 ≤ 0.7 := by
    linarith only [pow_le_pow_left₀ halfUnit_pos.le halfUnit_bound 2,
      pow_le_pow_left₀ halfUnit_pos.le halfUnit_bound 3]
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ t^3)]

theorem signed_signalNorm_half_energy {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    (2*signalNorm t (1/2))^2 ≤ (pairScoreVariance+1.1*t^2)*t^2 := by
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have ht3 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
  have hpoly : gNorm (halfPoly t) ≤ 0.123*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [halfPoly_energy]
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gNorm_nonneg _) halfQuadratic_norm 2)
      (show 0 ≤ t^4 by positivity)
    linarith only [hq,ht3,mul_le_mul_of_nonneg_left pairScoreVariance_band.2.le (sq_nonneg t),
      sq_nonneg t]
  have hu := (signalNorm_half t).trans
    (add_le_add (le_refl _) (signed_halfRest_bound ht he))
  have hu2 := pow_le_pow_left₀ (show 0 ≤ signalNorm t (1/2) from Real.sqrt_nonneg _) hu 2
  have hb := mul_le_mul_of_nonneg_right hpoly (show 0 ≤ t^3 by positivity)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gNorm_nonneg _) halfQuadratic_norm 2)
    (show 0 ≤ t^4 by positivity)
  linarith only [hu2,halfPoly_energy t,hb,hq,
    mul_le_mul_of_nonneg_left ht2 (show 0 ≤ t^4 by positivity), show 0 ≤ t^4 by positivity]

theorem signed_signal_lead {t k : ℝ} (ht : 0 < t) (he : t ≤ 0.015) (hk : 3 ≤ k) :
    k*signalNorm t (1/k) ≤ 0.202*t := by
  have hx : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h := signal_lead_spectral hk hx
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have hv := mul_le_mul_of_nonneg_right pairScoreVariance_band.2.le (sq_nonneg t)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,signed_signalNorm_half_energy ht he,signalCoeff_two_bound hx,hv,
    mul_le_mul_of_nonneg_right ht2 (sq_nonneg t),sq_nonneg t]

theorem signed_signalExcess_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    (∫ y, signalExcess t y ^ 2 ∂standardG) ≤ 0.367*t^2 := by
  let d := (t*capBiasUnit)^2
  have hd : d ≤ 0.63662*t^2 := by
    unfold d
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (sq_nonneg _)
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have hdu : d ≤ 0.00015 := by linarith
  have h0 : 0 ≤ d := sq_nonneg _
  have h1 := (tilt_factor_bound h0 (by linarith)).1
  have hH : 0.6366*t ≤ oddGaussianTail (t*capBiasUnit) := by
    have hu : 0 ≤ t*capBiasUnit := mul_nonneg ht.le biasUnit_pos.le
    have hlo : 0.63661977*t ≤ capBiasUnit*(t*capBiasUnit) := by
      linarith [mul_le_mul_of_nonneg_right biasUnit_bounds.1 ht.le]
    have hl := (oddGaussianTail_bounds hu).1
    have hco : 1-(0.00015:ℝ)/6 ≤ 1-(t*capBiasUnit)^2/6 := by
      change _ ≤ 1-d/6
      linarith
    exact (by linarith : 0.6366*t ≤ 0.63661977*t*(1-0.00015/6)).trans
      ((mul_le_mul hlo hco (by norm_num) (mul_nonneg biasUnit_pos.le hu)).trans hl)
  have h2 := mul_le_mul_of_nonneg_left hH ht.le
  have h3 := mul_le_mul_of_nonneg_right hdu (sq_nonneg t)
  have h4 : 1+t^2-2*t*oddGaussianTail (t*capBiasUnit) ≤ (1-d)*(1+0.367*t^2) := by
    linarith only [hd,h2,h3,sq_nonneg t]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos d).le
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  rw [signalExcess_second hp]
  apply sub_le_iff_le_add.mpr
  apply h5.trans
  rw [← mul_assoc,mul_comm (Real.exp d),add_comm (0.367*t^2)]
  exact mul_le_of_le_one_left (by positivity) h1

theorem signed_signalNorm_bound {t x : ℝ} (ht : 0 < t) (he : t ≤ 0.015)
    (hx : x ∈ Icc (0:ℝ) 1) : signalNorm t x ≤ (0.606*t)*x := by
  have h : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h0 := (normalCoeff_zero (signalExcess_lp t)).trans (signalExcess_mean h)
  have h1 := (normalCoeff_one (signalExcess_lp t)).trans (signalExcess_first h)
  have hm := signalNorm_parseval t hx
  have hn := (normalCoeff_parseval (signalExcess_lp t)).mul_left (x^2)
  have hs := hasSum_le (fun n => by
    by_cases h2 : 2 ≤ n
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.1 hx.2 h2) (sq_nonneg _)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · simp [h0]
      · simp [h1]) hm hn
  have hg := mul_le_mul_of_nonneg_left (signed_signalExcess_bound ht he) (sq_nonneg x)
  apply le_of_sq_le_sq _ (by have := hx.1; positivity)
  linarith only [hs,hg,mul_nonneg (sq_nonneg t) (sq_nonneg x)]

theorem signed_capD_high {t : ℝ} {k : ℕ} (ht : 0 < t) (he : t ≤ 0.015)
    (hk : 3 ≤ k) : capD (signalC t 1) k ≤ 0.219*t := by
  let s : ℝ := 0.606*t
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hu : 2.72*s < 1 := by dsimp [s]; linarith
  have hm := signalC_mean (by rw [abs_of_pos ht]; linarith : |t| ≤ 1) 1
  have hbound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : avgMagnitude (signalC t 1) x ≤ s*x := by
    rw [signalC_norm,norm_one,one_mul]
    exact signed_signalNorm_bound ht he hx
  have hb := seriesTerm_bound (by decide : 0 < 2) (by omega : 2 ≤ k) hs hu
  rw [seriesTerm_two] at hb
  have hsum : capD (signalC t 1) k ≤ (k:ℝ)*avgMagnitude (signalC t 1) (1/k) +
      2*s^2/(1-2.72*s) := (cap_integer (by omega : 2 ≤ k) (signalC_lp t 1) hm).trans
    (add_le_add le_rfl ?_)
  swap
  · apply le_trans _ hb
    apply Finset.sum_le_sum
    intro j hj
    exact binomial_basic (by omega : 0 < k) (avgMagnitude_nonneg _ _)
      (hbound _ (index_fraction (by omega) (Finset.mem_Icc.mp hj).2))
  have hlead := signed_signal_lead (k := (k:ℝ)) ht he (by exact_mod_cast hk)
  rw [signalC_norm,norm_one,one_mul] at hsum
  have hrest : 2*s^2/(1-2.72*s) ≤ 0.017*t := by
    rw [div_le_iff₀ (by linarith : 0 < 1-2.72*s)]
    dsimp [s]
    nlinarith only [mul_le_mul_of_nonneg_right he ht.le]
  linarith only [hsum,hlead,hrest]

/-- The scalar likelihood estimate holds for all real exponents at least two. -/
theorem signed_capPhi_signal {t q : ℝ} (ht : 0 < t) (he : t ≤ 0.015) (hq : 2 ≤ q) :
    capPhi (signalC t 1) q ≤ 1+0.0609*t^2 := by
  have h2 : capD (signalC t 1) 2 ≤ √(0.0609*t^2) :=
    Real.sqrt_le_sqrt (by linarith only [signed_capPhi_pair ht he])
  have h3 (k : ℕ) (hk : 3 ≤ k) : capD (signalC t 1) k ≤ 0.9*√(0.0609*t^2) := by
    have hc : 0.245*t ≤ √(0.0609*t^2) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg t])
    exact (signed_capD_high ht he hk).trans (by linarith)
  have hd := capD_envelope hq (signalC_lp t 1)
    (signalC_mean (by rw [abs_of_pos ht]; linarith) 1) h2 h3
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ (0.0609:ℝ)*t^2)] using capPhi_of_capD hd

theorem signed_likelihoodLift_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) {t : ℝ} (ht : 0 < |t|) (he : |t| ≤ 0.015) :
    (∫ z, ‖likelihoodLift ho t 1 z‖^2 ∂gaussianRows κ) ≤
      (1+0.0609*t^2)^reportTrace B := by
  refine cap_BL_uniform ho hl (signalC_lp t 1) (signalC_mean (by linarith) 1)
    (by positivity) ?_
  intro q hq
  rw [capPhi_signal_abs,← sq_abs t]
  exact signed_capPhi_signal ht he hq

theorem signed_projection_likelihood {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) {t : ℝ} (ht : 0 < |t|) (he : |t| ≤ 0.015) :
    ∃ L : (κ → ℝ) → ℝ,
      ProjectedDensity (projectRows B) (signInput ι t) (gaussianRows κ) L ∧
      MemLp L 2 (gaussianRows κ) ∧
      (∫ z, L z^2 ∂gaussianRows κ) ≤ (1+0.0609*t^2)^reportTrace B := by
  obtain ⟨L,hd,hi,hc⟩ := likelihood_exists ho (show |t| ≤ 1 by linarith)
  refine ⟨L,hd,hi,?_⟩
  rw [← likelihoodLift_one_energy ho hi hc]
  exact signed_likelihoodLift_bound ho hl ht he

/-- (signedchi) for either centered sign law and any finite orthonormal rank. -/
theorem signed_likelihood_second {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : κ → ι → ℝ} (ho : OrthoRows b) (hl : HalfCap b) {t : ℝ}
    (ht : 0 < |t|) (he : |t| ≤ 0.015) :
    ∃ L : (κ → ℝ) → ℝ,
      ProjectedDensity (observeRows b) (signSample ι t) (gaussianRows κ) L ∧
      MemLp L 2 (gaussianRows κ) ∧
      (∫ z, L z^2 ∂gaussianRows κ) ≤ (1+0.0609*t^2)^Fintype.card κ := by
  let B : κ → Option ι → ℝ := fun j => appendReal (b j) 0
  have hb : OrthoRows B := by
    intro j k
    rw [Fintype.sum_option]
    simpa only [B,appendReal,zero_mul,zero_add] using ho j k
  have hB : ∀ i, leverage B (some i) ≤ 1/2 := (halfCap_iff_leverage ho).mp hl
  obtain ⟨L,hL,hi,hq⟩ := signed_projection_likelihood hb hB ht he
  have hobs : projectRows B = observeRows b ∘ Prod.fst := by
    funext r j
    change rowRead (appendReal (b j) 0) (appendReal r.1 r.2) = rowRead (b j) r.1
    rw [rowRead_append,zero_mul,zero_add]
  have hmap : (signInput ι t).map (projectRows B) = (signSample ι t).map (observeRows b) := by
    rw [hobs,← Measure.map_map (observeRows_meas b) measurable_fst,signInput,
      Measure.map_fst_prod,measure_univ,one_smul]
  have htrace : reportTrace B = (Fintype.card κ : ℝ) := leverage_trace ho
  refine ⟨L,⟨hL.1,hL.2.1,hmap ▸ hL.2.2⟩,hi,?_⟩
  simpa only [htrace,Real.rpow_natCast] using hq

end
end V8.RealModel


