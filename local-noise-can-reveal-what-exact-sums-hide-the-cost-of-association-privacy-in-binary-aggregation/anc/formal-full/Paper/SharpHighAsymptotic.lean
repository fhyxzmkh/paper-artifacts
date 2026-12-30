import Paper.SharpHighScaled
import Paper.Targets
import Paper.IrregularScoreLimit

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

private noncomputable def localizedLimitCutoff (M x : ℝ) : ℝ :=
  (((M^2+x)/(1-x)+Real.pi^2*x)⁻¹)/(4*(1+x))

private theorem localizedLimitCutoff_tendsto {M : ℝ} (hM : 0 < M) :
    Tendsto (localizedLimitCutoff M) (𝓝 0) (𝓝 (1/(4*M^2))) := by
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have hD₁ := (tendsto_const_nhds (x := M^2)).add h₀
  have hD₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub h₀
  have hD : Tendsto (fun x : ℝ => (M^2+x)/(1-x)+Real.pi^2*x) (𝓝 0) (𝓝 (M^2)) := by
    simpa only [Pi.div_apply,add_zero,sub_zero,div_one,mul_zero] using
      (hD₁.div hD₂ (by norm_num)).add (h₀.const_mul (Real.pi^2))
  have hE := (tendsto_const_nhds (x := (1 : ℝ))).add h₀
  have H := (hD.inv₀ (by positivity)).div (hE.const_mul 4) (by norm_num)
  simp only [add_zero,mul_one] at H
  have he : (M^2)⁻¹/4 = 1/(4*M^2) := by field_simp
  rw [he] at H
  exact H

theorem scaledRisk_eventually_lower_of_local_experiment
    {n T : ℕ → ℕ} (mode : DecoderMode) (Q : ∀ j, Channel (T j)) (e : ℕ → ℝ) {M : ℝ} (hM : 0 < M)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (he₀ : ∀ᶠ j in atTop, 0 ≤ e j)
    (hlocal : ∀ K : ℝ, M^2 < K → ∀ᶠ j in atTop,
      ∃ t : Fin (T j), ∃ m ∈ Set.Icc (0 : ℝ) 1, (T j : ℝ)*m^2 ≤ K ∧
        (match mode with
        | .joint => ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
            TV (tiltedRelease (Q j) (n j) t θ) (idealHardCoordinateMass (Q j) t (θ*m)) ≤ e j
        | .coordinate => e j = 0 ∧ ∃ μ, Calibrated (Q j) μ ∧ m = μ t)) :
    ∀ c : ℝ, c < 1/(4*M^2) → ∀ᶠ j in atTop,
      c ≤ ((n j : ℝ)/(T j : ℝ))*mode.risk (n j) (Q j) := by
  intro c hc
  let a (j : ℕ) := ((j : ℝ)+1)⁻¹
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun r =>
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop r)).mono
        fun _ hj => by linarith)
  have hL := ((localizedLimitCutoff_tendsto hM).comp ha).eventually (lt_mem_nhds hc)
  have hA := ha.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨j₀,hL₀,hA₀⟩ := (hL.and hA).exists
  let x := a j₀
  have hx : 0 < x := by unfold x a; positivity
  have hx₁ : x < 1 := hA₀
  have hcut : c < localizedLimitCutoff M x := hL₀
  let H := (Real.sqrt x)⁻¹
  have hH : 0 < H := inv_pos.mpr (Real.sqrt_pos.2 hx)
  have hH₂ : Real.pi^2/H^2 = Real.pi^2*x := by
    unfold H
    rw [inv_pow, Real.sq_sqrt hx.le, div_inv_eq_mul]
  let K := M^2+x
  have hK : M^2 < K := by unfold K; linarith
  have hK₀ : 0 ≤ K := by unfold K; positivity
  have ht : Tendsto (fun j => H * Real.sqrt (aspectRatio n T j)) atTop (𝓝 0) := by
    have hh := ((Real.continuous_sqrt.tendsto 0).comp hr).const_mul H
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using hh
  have hT' : Tendsto (fun j => (T j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have hSmall : Tendsto (fun j => (1+x⁻¹)/(T j : ℝ) + 8*H^2*e j) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hT'.const_div_atTop (1+x⁻¹)).add
      (he.const_mul (8*H^2))
  have hCut : Tendsto (fun j =>
      ((K/(1-x)+Real.pi^2/H^2)⁻¹-((1+x⁻¹)/(T j : ℝ)+8*H^2*e j))/(4*(1+x)))
      atTop (𝓝 (localizedLimitCutoff M x)) := by
    have hh := ((tendsto_const_nhds (x := (K/(1-x)+Real.pi^2/H^2)⁻¹)).sub hSmall).div_const
      (4*(1+x))
    simpa only [sub_zero,hH₂,K,localizedLimitCutoff] using hh
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hT.eventually (eventually_gt_atTop 0),
    hlocal K hK,he₀,ht.eventually (gt_mem_nhds (Real.sqrt_pos.2 hx)),
    hCut.eventually (lt_mem_nhds hcut)] with j hj hTj hjL hE hRatio hF
  obtain ⟨t,m,hm,hmK,hC⟩ := hjL
  have hA : H * Real.sqrt ((T j : ℝ)/(n j : ℝ)) ≤ 1 :=
    hRatio.le.trans (by simpa using Real.sqrt_le_sqrt hx₁.le)
  have hB : (m*(H * Real.sqrt ((T j : ℝ)/(n j : ℝ))))^2 ≤ x := by
    have hPos : 0 ≤ H * Real.sqrt ((T j : ℝ)/(n j : ℝ)) := by positivity
    have h := (mul_le_of_le_one_left hPos hm.2).trans hRatio.le
    exact (pow_le_pow_left₀ (mul_nonneg hm.1 hPos) h 2).trans_eq (Real.sq_sqrt hx.le)
  cases mode with
  | joint =>
    refine hF.le.trans (localized_scaled_jointRisk_lower (Q j) t hj hTj hH hx hm.1
      hE hK₀ hx.le hx₁ hmK hA hB ?_)
    intro θ hθ
    exact hC θ ⟨(neg_le_neg hA).trans hθ.1,hθ.2.trans hA⟩
  | coordinate =>
    obtain ⟨heq, μ, hcal, rfl⟩ := hC
    rw [heq,mul_zero,add_zero] at hF
    exact hF.le.trans (localized_scaled_coordinateRisk_lower (Q j) t hj hTj hcal
      hH hx hK₀ hx₁ hmK hA hB)

theorem scaledRisk_liminf_lower_of_local_experiment
    {n T : ℕ → ℕ} (mode : DecoderMode) (Q : ∀ j, Channel (T j)) (e : ℕ → ℝ) {M : ℝ} (hM : 0 < M)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (he₀ : ∀ᶠ j in atTop, 0 ≤ e j)
    (hlocal : ∀ K : ℝ, M^2 < K → ∀ᶠ j in atTop,
      ∃ t : Fin (T j), ∃ m ∈ Set.Icc (0 : ℝ) 1, (T j : ℝ)*m^2 ≤ K ∧
        (match mode with
        | .joint => ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
            TV (tiltedRelease (Q j) (n j) t θ) (idealHardCoordinateMass (Q j) t (θ*m)) ≤ e j
        | .coordinate => e j = 0 ∧ ∃ μ, Calibrated (Q j) μ ∧ m = μ t)) :
    ((1 / (4*M^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop := by
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨r,hwr,hr'⟩ := exists_between hw
  have hcoe : ((r.toReal : ℝ) : EReal) = r :=
    EReal.coe_toReal (ne_of_lt (hr'.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwr))
  have hc : r.toReal < 1/(4*M^2) := by
    rw [← hcoe] at hr'
    exact EReal.coe_lt_coe_iff.1 hr'
  filter_upwards [scaledRisk_eventually_lower_of_local_experiment mode Q e hM hn hT hr he he₀
    hlocal _ hc] with j hj
  apply hwr.trans_le
  rw [← hcoe]
  exact EReal.coe_le_coe_iff.2 hj

end Paper
