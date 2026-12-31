import V8Math.RankPivotKernel
import Mathlib.Probability.Moments.Variance

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 720000

namespace V8.RealModel.Ranks
noncomputable section

private theorem conditional_variance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F a : Ω → ℝ} (hF : MemLp F 2 P) (hA : MemLp a 2 P)
    (hmean : (∫ u, F u ∂P) = ∫ u, a u ∂P)
    (hmom : (∫ u, a u*F u ∂P) = ∫ u, a u^2 ∂P) :
    variance a P ≤ variance F P := by
  have hC : covariance a F P = variance a P := by
    rw [covariance_eq_sub hA hF,variance_eq_sub hA]
    simp only [Pi.mul_apply,Pi.pow_apply,hmom,hmean,pow_two]
  have hv := variance_nonneg (a-F) P
  rw [variance_sub hA hF,hC] at hv
  linarith only [hv]

theorem covariance_le_of_rank_conditional_means {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    {F G : Reports (n+2) → ℝ} (hF : MemLp F 2 (uniformSample (n+2)))
    (hG : MemLp G 2 (uniformSample (n+2))) {a b : PivotInterval → ℝ}
    (ma : Measurable a) (mb : Measurable b)
    (ha : MemLp a 2 (unitRankLaw r)) (hb : MemLp b 2 (unitRankLaw r))
    (hF₁ : (∫ u, F u ∂uniformSample (n+2)) = ∫ u, a (unitRank r u) ∂uniformSample (n+2))
    (hG₁ : (∫ u, G u ∂uniformSample (n+2)) = ∫ u, b (unitRank r (mirror u)) ∂uniformSample (n+2))
    (hF₂ : (∫ u, a (unitRank r u)*F u ∂uniformSample (n+2)) =
      ∫ u, a (unitRank r u)^2 ∂uniformSample (n+2))
    (hG₂ : (∫ u, b (unitRank r (mirror u))*G u ∂uniformSample (n+2)) =
      ∫ u, b (unitRank r (mirror u))^2 ∂uniformSample (n+2))
    (hFG : (∫ u, F u*G u ∂uniformSample (n+2)) =
      ∫ u, a (unitRank r u)*b (unitRank r (mirror u)) ∂uniformSample (n+2)) :
    |covariance F G (uniformSample (n+2))| ≤
      (((r.val:ℝ)+1)/(((n-r.val:ℕ):ℝ)+2))*
        sqrt (variance F (uniformSample (n+2)))*sqrt (variance G (uniformSample (n+2))) := by
  let P := uniformSample (n+2)
  let μ := unitRankLaw r
  let T := unitRank r
  let S := unitRank r ∘ mirror
  have hT : MeasurePreserving T P μ := unitRank_preserving r
  have hS : MeasurePreserving S P μ := hT.comp (mirror_law _)
  let μa := ∫ t, a t ∂μ
  let μb := ∫ t, b t ∂μ
  let ac (t : PivotInterval) := a t-μa
  let bc (t : PivotInterval) := b t-μb
  have ha' : MemLp ac 2 μ := ha.sub (memLp_const μa)
  have hb' : MemLp bc 2 μ := hb.sub (memLp_const μb)
  let A := ha'.toLp ac
  let B := hb'.toLp bc
  have hTae := hT.quasiMeasurePreserving.ae ha'.coeFn_toLp
  have hSae := hS.quasiMeasurePreserving.ae hb'.coeFn_toLp
  have dT : IdentDistrib T id P μ := ⟨hT.measurable.aemeasurable,measurable_id.aemeasurable,
    by rw [Measure.map_id,hT.map_eq]⟩
  have dS : IdentDistrib S id P μ := ⟨hS.measurable.aemeasurable,measurable_id.aemeasurable,
    by rw [Measure.map_id,hS.map_eq]⟩
  have dA : IdentDistrib (a ∘ T) a P μ := dT.comp ma
  have dB : IdentDistrib (b ∘ S) b P μ := dS.comp mb
  have hA0 : MemLp (a ∘ T) 2 P := ha.comp_measurePreserving hT
  have hB0 : MemLp (b ∘ S) 2 P := hb.comp_measurePreserving hS
  have hVarA : variance a μ ≤ variance F P := dA.variance_eq.symm.trans_le
    (conditional_variance_le hF hA0 hF₁ hF₂)
  have hVarB : variance b μ ≤ variance G P := dB.variance_eq.symm.trans_le
    (conditional_variance_le hG hB0 hG₁ hG₂)
  have hCov : covariance F G P = covariance (a ∘ T) (b ∘ S) P := by
    rw [covariance_eq_sub hF hG,covariance_eq_sub hA0 hB0]
    simp only [Pi.mul_apply,Function.comp_apply,hF₁,hG₁,hFG,P,T,S]
  have hIntCov : covariance (a ∘ T) (b ∘ S) P =
      ∫ z, A (T z)*B (S z) ∂P := by
    unfold covariance
    apply integral_congr_ae
    filter_upwards [hTae,hSae] with z hAz hBz
    change A (T z) = ac (T z) at hAz
    change B (S z) = bc (S z) at hBz
    rw [hAz,hBz]
    unfold ac bc μa μb
    rw [dA.integral_eq,dB.integral_eq]
    rfl
  have hBorth : inner ℝ B (monoLp μ 0) = 0 := by
    rw [L2.inner_def]
    have he : (fun t => inner ℝ (B t) (monoLp μ 0 t)) =ᵐ[μ] bc := by
      filter_upwards [hb'.coeFn_toLp,polyLp_coe μ (Polynomial.X^0)] with t h₁ h₂
      change B t = bc t at h₁
      change monoLp μ 0 t = (Polynomial.X^0 : Polynomial ℝ).eval (t:ℝ) at h₂
      rw [Real.inner_apply,h₁,h₂,pow_zero,Polynomial.eval_one,mul_one]
    rw [integral_congr_ae he]
    unfold bc
    rw [integral_sub (hb.integrable one_le_two) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have normLp_centered {g : PivotInterval → ℝ} (hg : MemLp g 2 μ)
      (hc : MemLp (fun x => g x-(∫ x, g x ∂μ)) 2 μ) :
      ‖hc.toLp (fun x => g x-(∫ x, g x ∂μ))‖ = sqrt (variance g μ) := by
    let L := hc.toLp (fun x => g x-(∫ x, g x ∂μ))
    have hs : ‖L‖^2 = variance g μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def,variance_eq_integral hg.aemeasurable]
      apply integral_congr_ae
      filter_upwards [hc.coeFn_toLp] with t ht
      change L t = _ at ht
      simp only [Real.inner_apply,ht,pow_two]
    exact (Real.sqrt_sq (norm_nonneg L)).symm.trans (congrArg sqrt hs)
  rw [hCov,hIntCov]
  have hExact := rank_pivot_maximal_correlation r hrs A B hBorth
  rw [show ‖A‖ = sqrt (variance a μ) from normLp_centered ha ha',
      show ‖B‖ = sqrt (variance b μ) from normLp_centered hb hb'] at hExact
  exact hExact.trans (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hVarA) (by positivity))
    (sqrt_le_sqrt hVarB) (sqrt_nonneg _) (by positivity))

end
end V8.RealModel.Ranks
