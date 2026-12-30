import Paper.LargeOrderMedian
import Paper.HardMedianCoordinate
import Paper.RateBias
import Paper.RateAtGain
import Paper.Boundaries

set_option autoImplicit false

namespace Paper

open Set Filter

private theorem exists_hardCoordinate_error_threshold {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ n T : ℕ, N ≤ n → N ≤ T →
      C * ((Real.sqrt (Real.sqrt T))⁻¹ + (Real.sqrt n)⁻¹) ≤ 1/8 := by
  let L := 16*C + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have ht : Tendsto (fun t : ℕ => Real.sqrt (Real.sqrt (t : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hn : Tendsto (fun t : ℕ => Real.sqrt (t : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nt,hNt⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop L))
  obtain ⟨Nn,hNn⟩ := eventually_atTop.1 (hn.eventually (eventually_ge_atTop L))
  refine ⟨max Nt Nn, fun n T hNn' hNt' => ?_⟩
  have hs := inv_anti₀ hL (hNt T ((le_max_left _ _).trans hNt'))
  have hr := inv_anti₀ hL (hNn n ((le_max_right _ _).trans hNn'))
  exact (mul_le_mul_of_nonneg_left (add_le_add hs hr) hC.le).trans (by
    rw [show C*(L⁻¹+L⁻¹) = 2*C/L by ring]
    apply (div_le_iff₀ hL).mpr
    dsimp [L]
    linarith)

private theorem largeOrder_leak_small {n T : ℕ} (hn : 2 ≤ n) {δ d : ℝ}
    (hd : 0 ≤ d) (hδ : d ≤ δ) (hJ : 256 ≤ momentOrder n T δ) : d ≤ 1/8 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := hδ.trans (tolerance_le_momentOrder_power (T := T) hn (hd.trans hδ))
  have h₂ : (n : ℝ) ^ (1 - momentOrder n T δ) ≤ (n : ℝ)^(-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine h₁.trans (h₂.trans ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hInv : ((n : ℝ)^3)⁻¹ ≤ ((2 : ℝ)^3)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hn' 3)
  norm_num at hInv
  change ((n : ℝ)^((3 : ℕ) : ℝ))⁻¹ ≤ 1/8
  rw [Real.rpow_natCast]
  exact hInv

/-- The large-J rate branch from the uniform even-moment estimate. -/
theorem largeOrder_rate_lower_of_moment_extraction (ε γ B : ℝ) (hε : 0 < ε)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    {C : ℝ} (hC : 0 < C)
    (hMom : ∀ T n h : ℕ, 2 ≤ h → h ≤ T → T ≤ n → Even h →
      ∀ (Q : Channel T) (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1),
      PureLDP Q ε → Calibrated Q μ → D Q n ≤ 1/8 →
      |(∑ u, (averagedMask Q).weight u*(normalizedSignSum u)^h) -
          (∑ u, (productMask μ hμ).weight u*(normalizedSignSum u)^h)| ≤
      C^h*(h : ℝ)^(10*h : ℕ) *
        ((n : ℝ)^((h : ℝ)/2-1)*D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → T ≤ n →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → 256 ≤ momentOrder n T δ →
        ∀ (Q : Channel T) (μ : Fin T → ℝ), PureLDP Q ε → Calibrated Q μ → D Q n ≤ δ →
          (Regular Q γ B → c * rateTarget n T δ ≤ jointRisk n Q) ∧
          c * rateTarget n T δ ≤ coordinateRisk n Q := by
  let K : ℝ := 8192 * Real.exp ε
  let ξ : ℝ := (16*(K+1))⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ1 : ξ ≤ 1 := by
    unfold ξ
    exact (inv_le_one₀ (by positivity)).mpr (by linarith)
  have hξK : ξ*K ≤ 1/16 := by
    unfold ξ
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨A, E, hA, _, NL, _, hHard⟩ := hardCoordinateLemma (B := B) hε hγ hγ₁
  obtain ⟨NS, _, hSelect⟩ := exists_hardCoordinate_below_median ε B
  obtain ⟨NE, hNE⟩ := exists_hardCoordinate_error_threshold hA
  obtain ⟨M, hM⟩ := exists_nat_gt (max C (8/ξ))
  let N := max (max 8 M) (max NL (max NS NE))
  refine ⟨ξ/32, by positivity, N, by dsimp [N]; omega, ?_⟩
  intro n T hn hT hTn δ hδ₀ hδ₁ hJ Q μ hQ hcal hD
  have hNn : M ≤ n := by dsimp [N] at hn; omega
  have hNT : M ≤ T := by dsimp [N] at hT; omega
  have hlT : 8 ≤ T := by dsimp [N] at hT; omega
  have hln : 2 ≤ n := by dsimp [N] at hn; omega
  have hzT : 0 < T := by omega
  have hzn : 0 < n := by omega
  have hC₁ : C ≤ n := (le_max_left _ _).trans (hM.le.trans (show (M : ℝ) ≤ n by exact_mod_cast hNn))
  have hNN : 8 ≤ ξ*(n : ℝ) := by
    have hh := (le_max_right C (8/ξ)).trans (hM.le.trans (show (M : ℝ) ≤ n by exact_mod_cast hNn))
    simpa only [mul_comm ξ] using (div_le_iff₀ hξ).mp hh
  have hTT : 8 ≤ ξ*(T : ℝ) := by
    have hh := (le_max_right C (8/ξ)).trans (hM.le.trans (show (M : ℝ) ≤ T by exact_mod_cast hNT))
    simpa only [mul_comm ξ] using (div_le_iff₀ hξ).mp hh
  have hμ (t : Fin T) := ScalarRisk.calibrated_gain_mem_Icc hcal t
  let h := lowerMomentOrder n T δ
  obtain ⟨he,h4,_,_,h2⟩ := lowerMomentOrder_bounds hln hzT hδ₀ hδ₁ hJ
  have hd₀ : 0 ≤ D Q n := (D_mem_unitInterval Q n).1
  have hGap := hMom T n h (by dsimp [h]; omega) (by dsimp [h]; omega) hTn he Q μ hμ hQ hcal
    (largeOrder_leak_small hln hd₀ hD hJ)
  have hGap' := hGap.trans (lowerMomentOrder_error_bound hln hTn hzT hd₀ hD hδ₁ hJ hC.le hC₁)
  have hTwo : (2 : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hln)
  obtain ⟨v,hv,hl,hg⟩ := largeOrder_exists_median Q μ hQ hcal hμ hln hlT hδ₀ hδ₁ hJ (hGap'.trans hTwo)
  let b := rateBias n T δ ξ
  have htransfer := rateBias_empirical_transfer hln hzT hδ₀ hδ₁ hξ hNN hTT
  have htest (t : Fin T) (ht : μ t ≤ v) :
      b ∈ Icc (-1 : ℝ) 1 ∧ Real.sqrt ((n : ℝ)*(b*μ t)^2) ≤ 1/4 := by
    have hJ₀ : 0 ≤ momentOrder n T δ := by linarith
    have ht' := pow_le_pow_left₀ (hμ t).1 ht 2
    have ht'' := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg T)) hJ₀).trans hg
    obtain ⟨hb,_,htilt⟩ := rateBias_specs hln hzT hδ₀ hδ₁ hξ hξ1 hξK ht''
    exact ⟨hb,htilt⟩
  refine ⟨?_,?_⟩
  · intro hreg
    obtain ⟨t,ht,hgood⟩ := hSelect T (by dsimp [N] at hT; omega) Q μ γ v hQ hreg hl
    obtain ⟨hb,hlow⟩ := htest t ht
    have hh := (hHard n T hln (by dsimp [N] at hT; omega) Q μ hQ hcal hreg).2 t hgood
    refine htransfer.trans (jointRisk_lower_of_small_tilt Q t hzn hcal hb hlow ?_)
    intro θ hθ
    rw [show tiltedRelease Q n t θ = fun k =>
      ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j))*releaseMass Q x k from
      funext (tiltedRelease_eq_input_mixture Q n t θ)]
    exact (hh θ hθ).trans (hNE n T (by dsimp [N] at hn; omega) (by dsimp [N] at hT; omega))
  · have hs : (∅ : Finset (Fin T)).card < T/2 := by simp; omega
    obtain ⟨t,_,ht⟩ := exists_below_median_outside μ hl ∅ hs
    obtain ⟨hb,hlow⟩ := htest t ht
    exact htransfer.trans (coordinateRisk_lower_of_small_tilt Q t hzn hcal hb (hlow.trans (by norm_num)))

end Paper
