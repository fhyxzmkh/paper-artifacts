import Paper.SharpHighAsymptotic
import Paper.HardCoordinateLemma
import Paper.ExactBridge

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem scaledJointRisk_liminf_lower_of_gain_upper
    {n T : ℕ → ℕ} (Q : ∀ j, Channel (T j)) (μ : ∀ j, Fin (T j) → ℝ)
    {ε γ B M : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 < M)
    (hP : ∀ j, PureLDP (Q j) ε) (hC : ∀ j, Calibrated (Q j) (μ j))
    (hR : ∀ j, Regular (Q j) γ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (hGain : ∀ c : ℝ, M < c → ∀ᶠ j in atTop,
      (∑ t, μ j t) / Real.sqrt (T j) ≤ c) :
    ((1 / (4*M^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*jointRisk (n j) (Q j) : ℝ) : EReal)) atTop := by
  obtain ⟨C,E,hC₀,hE,N,_,h⟩ := hardCoordinateLemma (B := B) hε hγ hγ₁
  let e (j : ℕ) := C * ((Real.sqrt (Real.sqrt (T j : ℝ)))⁻¹ + (Real.sqrt (n j : ℝ))⁻¹)
  have hN : Tendsto (fun j => Real.sqrt (n j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hT' : Tendsto (fun j => Real.sqrt (T j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)
  have hT'' := Real.tendsto_sqrt_atTop.comp hT'
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hT'').add (tendsto_inv_atTop_zero.comp hN)).const_mul C
    simpa only [Function.comp_apply,add_zero,mul_zero,e] using hh
  have he₀ : ∀ᶠ j in atTop, 0 ≤ e j := Eventually.of_forall fun j => by unfold e; positivity
  refine scaledRisk_liminf_lower_of_local_experiment .joint Q e hM hn hT hr he he₀ ?_
  intro K hK
  have hs : M < Real.sqrt K := by
    have hK₀ : 0 ≤ K := (sq_nonneg M).trans hK.le
    exact (sq_lt_sq₀ hM.le (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hK₀])
  let c := (M + Real.sqrt K)/2
  have hc : M < c := by unfold c; linarith
  have hc' : 0 < Real.sqrt K-c := by unfold c; linarith
  have hEa := (hT'.const_div_atTop E).eventually (gt_mem_nhds hc')
  filter_upwards [hn.eventually (eventually_ge_atTop 2),hT.eventually (eventually_ge_atTop N),
    hGain c hc,hEa] with j hnj hTj hG hErr
  obtain ⟨⟨t,ht,hv⟩,hComp⟩ := h (n j) (T j) hnj hTj (Q j) (μ j) (hP j) (hC j) (hR j)
  have hμ := (hC j t).1
  have hμ₁ := (calibrated_gain_lt_one_of_pureLDP (hC j) (hP j) t).le
  refine ⟨t,μ j t,⟨hμ.le,hμ₁⟩,?_,?_⟩
  · have hl : Real.sqrt (T j : ℝ) * μ j t ≤ Real.sqrt K := by linarith only [hv,hG,hErr]
    have hu := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hμ.le) hl 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ((sq_nonneg M).trans hK.le)] at hu
  · intro θ hθ
    have hLaw : tiltedRelease (Q j) (n j) t θ = fun k : Counts (n j) (T j) =>
        ∑ x : Matrix (n j) (T j), (∏ i, tiltedInputMass t θ (x i))*releaseMass (Q j) x k :=
      funext (tilted_aggregate_law (Q j) (n j) t θ)
    rw [hLaw]
    exact hComp t ht θ hθ

end Paper
