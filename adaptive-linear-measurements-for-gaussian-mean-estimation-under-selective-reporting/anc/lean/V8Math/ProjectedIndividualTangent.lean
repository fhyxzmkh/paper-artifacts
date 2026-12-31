import V8Math.ProjectedScoreError
import V8Math.ProjectedShift
import V8Math.ProjectedTailBridgeGain
import V8Math.ProjectedIndividualVariance
import V8Math.ProjectedIndividualOptimal

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel.TailBridge
noncomputable section

/-- The actual individual-read posterior loses at most the exact quadratic remainder in F.1. -/
theorem Safe.projected_individual_expected_tangent {I : Type} [Fintype I] {b : TailBridge}
    (hs : b.Safe 1) (hz : b.projectedScoreCentralRadius < 1) {a : ℝ} (ha : |a| ≤ 1) :
    (∫ x : I → ℝ, projectedKernel a (b.projectedRiskPotential (Fintype.card I) a)
      ((∑ i, b.score a (x i))+b.projectedRiskShift (Fintype.card I) a) ∂repetitions I (b.law a)) ≤
      (∫ x : I → ℝ, projectedBinaryGainIntegrand a (b.projectedRiskPotential (Fintype.card I) a)
        (b.projectedRiskShift (Fintype.card I) a) (b.projectedIndividualAction x) (∑ i, b.score a (x i))
        ∂repetitions I (b.law a)) + (32/27)*(Fintype.card I:ℝ)*b.projectedScoreError^2 := by
  let P := b.law a
  let M := repetitions I P
  let n := Fintype.card I
  let ψ := b.projectedRiskPotential n
  let y := b.projectedRiskShift n
  let S (x : I → ℝ) := ∑ i, b.score a (x i)
  let L (x : I → ℝ) := ∑ i, b.projectedLogRatio (x i)
  let w (x : I → ℝ) := b.projectedIndividualAction x
  let _ := hs.prob ha
  have hc : CenterTerm P (b.score a) := ⟨b.score_meas a, hs.score_lp ha, hs.mean_score ha⟩
  have hS : MemLp S 2 M := by
    have hS₀ : MemLp (proxyDiagonal (fun _ _ : I => (1:ℝ)) (b.score a)) 2 M := proxy_diag_lp _ hc
    have heq : (proxyDiagonal (fun _ _ : I => (1:ℝ)) (b.score a)) = S := by
      funext x
      simp [proxyDiagonal,S]
    rwa [heq] at hS₀
  have hSn : MemLp (fun x => S x+y a) 2 M := hS.add (memLp_const (y a))
  have hψ : ψ a ≤ 0 := hs.projected_risk_potential_nonpos ha n
  have hK := projected_kernel_integrable ha hψ hSn
  have hw : ∀ x, w x ∈ Icc (-1:ℝ) 1 := projected_individual_action_range
  have mw : Measurable w := hs.projected_individual_action_measurable
  obtain ⟨hB,hG⟩ := projected_gain_closed_bounded_path (abs_le.mp ha)
    (hs.projected_risk_shift_continuous n) (hs.projected_risk_potential_deriv n) mw hw
  have hClip : projectedGainParameterClip a = a :=
    projected_gain_parameter_clip_eq ⟨by linarith only [(abs_le.mp ha).1],
      by linarith only [(abs_le.mp ha).2]⟩
  have hF : MemLp (fun x => projectedGain a (ψ a) (w x)) 2 M := by
    have h := hB.test_bound.two (hB.meas a) (P := M)
    simpa only [hClip] using h
  have hi : Integrable (fun x => projectedActionGainDerivative a (ψ a) (y a) (w x)) M :=
    hG.integrable hB.slope
  have hj : Integrable (fun x => projectedGain a (ψ a) (w x)*S x) M := hF.integrable_mul hS
  have hb : Integrable (fun x => projectedBinaryGainIntegrand a (ψ a) (y a) (w x) (S x)) M :=
    hi.add hj
  have hvar : (∫ x, (S x+y a-L x)^2 ∂M) ≤ (n:ℝ)*b.projectedScoreError^2 := by
    have h := projected_individual_score_variance (I := I) hc
      hs.projected_log_ratio_continuous.measurable (hs.projected_score_error hz ha)
    simpa only [S,L,y,hs.projected_risk_shift_eq ha n] using h
  have hdiff : MemLp (fun x => S x-L x) 2 M := by
    have hmeas : Measurable (fun x => S x-L x) :=
      (Finset.measurable_sum _ fun i _ =>
        (b.score_meas a).comp (measurable_pi_apply i)).sub
        (Finset.measurable_sum _ fun i _ =>
          hs.projected_log_ratio_continuous.measurable.comp (measurable_pi_apply i))
    refine MemLp.of_bound hmeas.aestronglyMeasurable ((n:ℝ)*b.projectedScoreError) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    change |(∑ i : I, b.score a (x i)) - ∑ i : I, b.projectedLogRatio (x i)| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ i : I, |b.score a (x i) - b.projectedLogRatio (x i)|) ≤ ∑ _ : I, b.projectedScoreError :=
      Finset.sum_le_sum fun i _ => hs.projected_score_error hz ha (x i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n] using hsum
  have hd : Integrable (fun x => (S x+y a-L x)^2) M := by
    have h := (hdiff.add (memLp_const (y a))).integrable_sq
    change Integrable (fun x => (S x-L x+y a)^2) M at h
    simpa only [add_sub_right_comm] using h
  have hHi : Integrable
      (fun x => projectedBinaryGainIntegrand a (ψ a) (y a) (w x) (S x)+(32/27)*(S x+y a-L x)^2) M :=
    hb.add (hd.const_mul _)
  have hBnd := integral_mono hK hHi fun x => projected_binary_gain_tangent_sq
    (a := a) (p := ψ a) (y := y a) (z := L x) (S := S x) ha hψ
  rw [integral_add hb (hd.const_mul (32/27)),integral_const_mul] at hBnd
  calc
    _ ≤ (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w x) (S x) ∂M) +
        (32/27)*(∫ x, (S x+y a-L x)^2 ∂M) := hBnd
    _ ≤ (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w x) (S x) ∂M) +
        (32/27)*((n:ℝ)*b.projectedScoreError^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar (by norm_num : (0:ℝ) ≤ 32/27))
    _ = _ := by change _ = (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w x) (S x) ∂M) + _; ring

end
end V8.RealModel.TailBridge
