import V8Math.ProjectedRiskPotential
import V8Math.ProjectedGainCoordinates
import V8Math.ProxyAverage

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace V8.RealModel.TailBridge
noncomputable section

/-- The posterior mean divided by the endpoint magnitude on individual reports. -/
def projectedIndividualAction {I : Type} [Fintype I] (b : TailBridge) (x : I → ℝ) :=
  tanh (∑ i, b.projectedLogRatio (x i))

/-- The equal-prior normalized risk for an arbitrary decoder on individual reports. -/
def projectedIndividualRisk {I : Type} [Fintype I] (b : TailBridge) (w : (I → ℝ) → ℝ) :=
  ((∫ x, (w x-1)^2 ∂repetitions I (b.law 1)) +
    (∫ x, (w x+1)^2 ∂repetitions I (b.law (-1))))/2

variable {b : TailBridge} {l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.projected_individual_action_measurable {I : Type} [Fintype I] :
    Measurable (b.projectedIndividualAction : (I → ℝ) → ℝ) := by
  have hc : Continuous tanh := by
    change Continuous (fun t => tanh t)
    simp_rw [tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh (fun t => (cosh_pos t).ne')
  unfold projectedIndividualAction
  exact hc.measurable.comp (Finset.measurable_sum _ fun i _ =>
    hs.projected_log_ratio_continuous.measurable.comp (measurable_pi_apply i))

omit hs in
theorem projected_individual_action_range {I : Type} [Fintype I] (x : I → ℝ) :
    b.projectedIndividualAction x ∈ Icc (-1:ℝ) 1 :=
  ⟨(neg_one_lt_tanh _).le,(tanh_lt_one _).le⟩

private theorem Safe.projected_endpoint_iid_pdf_pos {I : Type} [Fintype I] (a : ℝ)
    (ha : |a| ≤ 1) (x : I → ℝ) : 0 < iidPDF I (b.pdf a) x :=
  Finset.prod_pos fun i _ => hs.pdf_pos ha (x i)

private theorem Safe.projected_individual_sum_log {I : Type} [Fintype I] (x : I → ℝ) :
    (∑ i, b.projectedLogRatio (x i)) =
      log (iidPDF I (b.pdf 1) x / iidPDF I (b.pdf (-1)) x)/2 := by
  have h₁ := hs.projected_endpoint_iid_pdf_pos 1 (by norm_num) x
  have h₂ := hs.projected_endpoint_iid_pdf_pos (-1) (by norm_num) x
  have hp (i : I) : b.pdf 1 (x i) ≠ 0 := (hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) _).ne'
  have hn (i : I) : b.pdf (-1) (x i) ≠ 0 := (hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) _).ne'
  rw [log_div h₁.ne' h₂.ne',iidPDF,iidPDF,log_prod (fun i _ => hp i),log_prod (fun i _ => hn i)]
  simp_rw [projectedLogRatio,log_div (hp _) (hn _)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

theorem Safe.projected_individual_action_ratio {I : Type} [Fintype I] (x : I → ℝ) :
    b.projectedIndividualAction x =
      (iidPDF I (b.pdf 1) x - iidPDF I (b.pdf (-1)) x) /
        (iidPDF I (b.pdf 1) x + iidPDF I (b.pdf (-1)) x) := by
  let P := iidPDF I (b.pdf 1) x
  let Q := iidPDF I (b.pdf (-1)) x
  have hp : 0 < P := hs.projected_endpoint_iid_pdf_pos 1 (by norm_num) x
  have hq : 0 < Q := hs.projected_endpoint_iid_pdf_pos (-1) (by norm_num) x
  have hsum : 0 < P+Q := add_pos hp hq
  have h : (P-Q)/(P+Q) ∈ Ioo (-1:ℝ) 1 :=
    ⟨(lt_div_iff₀ hsum).mpr (by linarith only [hp]),
      (div_lt_iff₀ hsum).mpr (by linarith only [hq])⟩
  change tanh (∑ i, b.projectedLogRatio (x i)) = (P-Q)/(P+Q)
  rw [hs.projected_individual_sum_log]
  change tanh (log (P/Q)/2) = _
  have he : artanh ((P-Q)/(P+Q)) = log (P/Q)/2 := by
    rw [artanh_eq_half_log ⟨h.1.le,h.2.le⟩]
    have hr : (1+(P-Q)/(P+Q))/(1-(P-Q)/(P+Q)) = P/Q := by
      field_simp [hsum.ne', hq.ne']
      ring
    rw [hr]
    ring
  rw [← he,tanh_artanh h]

/-- The posterior action attains the equal-prior normalized Bayes risk. -/
theorem Safe.projected_individual_optimal {I : Type} [Fintype I]
    {w : (I → ℝ) → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    b.projectedIndividualRisk (b.projectedIndividualAction : (I → ℝ) → ℝ) ≤
      b.projectedIndividualRisk w := by
  let P := b.law 1
  let Q := b.law (-1)
  let f := iidPDF I (b.pdf 1)
  let g := iidPDF I (b.pdf (-1))
  let v := (b.projectedIndividualAction : (I → ℝ) → ℝ)
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hq : |(-1:ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure P := hs.prob hp
  let _ : IsProbabilityMeasure Q := hs.prob hq
  have hb (w' : (I → ℝ) → ℝ) (mw' : Measurable w') (hw' : ∀ x, w' x ∈ Icc (-1:ℝ) 1)
      (R : Measure ℝ) [IsProbabilityMeasure R] : MemLp w' 2 (repetitions I R) :=
    MemLp.of_bound mw'.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (hw' x))
  have hChange (w' : (I → ℝ) → ℝ) (mw' : Measurable w') (hw' : ∀ x, w' x ∈ Icc (-1:ℝ) 1) :
      Integrable (fun x => (w' x-1)^2*f x) ∧ Integrable (fun x => (w' x+1)^2*g x) ∧
      b.projectedIndividualRisk w' = (∫ x, (w' x-1)^2*f x+(w' x+1)^2*g x)/2 := by
    have hpi : Integrable (fun x => (w' x-1)^2) (repetitions I P) :=
      ((hb w' mw' hw' P).sub (memLp_const 1)).integrable_sq
    have hqi : Integrable (fun x => (w' x+1)^2) (repetitions I Q) :=
      ((hb w' mw' hw' Q).add (memLp_const 1)).integrable_sq
    have hf := density_change_variables measurable_id (iid_volume_density I (hs.density hp))
      ((mw'.sub_const 1).pow_const 2) hpi
    have hg := density_change_variables measurable_id (iid_volume_density I (hs.density hq))
      ((mw'.add_const 1).pow_const 2) hqi
    refine ⟨hf.1,hg.1,?_⟩
    unfold projectedIndividualRisk
    have hf' := hf.2
    have hg' := hg.2
    simp only [Function.comp_apply,id_eq] at hf' hg'
    rw [hf',hg',← integral_add hf.1 hg.1]
  obtain ⟨hvw,hvq,hv⟩ := hChange v hs.projected_individual_action_measurable projected_individual_action_range
  obtain ⟨hww,hwq,hw'⟩ := hChange w mw hw
  rw [hv,hw']
  refine div_le_div_of_nonneg_right (integral_mono (hvw.add hvq) (hww.add hwq) fun x => ?_) (by norm_num)
  have hratio : v x = (f x-g x)/(f x+g x) := hs.projected_individual_action_ratio x
  have hpos : 0 < f x+g x := add_pos (hs.projected_endpoint_iid_pdf_pos 1 hp x)
    (hs.projected_endpoint_iid_pdf_pos (-1) hq x)
  have heq := (eq_div_iff hpos.ne').mp hratio
  have he :
      (w x-1)^2*f x+(w x+1)^2*g x - ((v x-1)^2*f x+(v x+1)^2*g x) =
        (f x+g x)*(w x-v x)^2 := by
    linear_combination (2*(w x-v x))*heq
  apply sub_nonneg.mp
  rw [he]
  positivity

end
end V8.RealModel.TailBridge
