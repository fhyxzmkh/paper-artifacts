import V8Math.AnalyticTail
import V8Math.PlaneRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gaussianChannel (a b : ℝ) (P : Measure ℝ) :=
  (P.prod standardG).map (planeMix a b)

theorem planeMix_meas (a b : ℝ) : Measurable (planeMix a b) := by
  unfold planeMix
  fun_prop

instance channel_prob (a b : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (gaussianChannel a b P) :=
  (Measure.isProbabilityMeasure_map_iff (planeMix_meas a b).aemeasurable).mpr inferInstance

theorem channel_shift (a b s : ℝ) (P : Measure ℝ) :
    gaussianChannel a b (P.map (fun x => x+s)) =
      (gaussianChannel a b P).map (fun x => x+a*s) := by
  have h := Measure.map_prod_map P standardG (measurable_id'.add_const s) measurable_id
  rw [Measure.map_id] at h
  rw [gaussianChannel,gaussianChannel,h,Measure.map_map (planeMix_meas _ _)
    ((measurable_id'.add_const s).prodMap measurable_id),
    Measure.map_map (measurable_id'.add_const _) (planeMix_meas _ _)]
  congr 1
  funext p
  change a*(p.1+s)+b*p.2 = a*p.1+b*p.2+a*s
  ring

theorem channel_reflect (a b : ℝ) (P : Measure ℝ) :
    gaussianChannel a b (P.map (fun x => -x)) =
      (gaussianChannel a b P).map (fun x => -x) := by
  have h := Measure.map_prod_map P standardG measurable_neg measurable_neg
  have hn : standardG.map (fun x : ℝ => -x) = standardG := by simp [standardG,gaussianReal_map_neg]
  rw [hn] at h
  rw [gaussianChannel,gaussianChannel,h,Measure.map_map (planeMix_meas _ _)
    (measurable_neg.prodMap measurable_neg),Measure.map_map measurable_neg (planeMix_meas _ _)]
  congr 1
  funext p
  change a*(-p.1)+b*(-p.2) = -(a*p.1+b*p.2)
  ring

def orthogonalPair {a b : ℝ} (h : a^2+b^2 = 1) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := planeRotate a b
  invFun := planeRotate a b
  left_inv := planeRotate_involution h
  right_inv := planeRotate_involution h
  measurable_toFun := planeRotate_meas _ _
  measurable_invFun := planeRotate_meas _ _

def channelWeight (a b : ℝ) (p : ℝ × ℝ) := signWeight (1/2) (planeMix a b p) * 1

theorem sign_channel_marginal (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    marginalL (channelWeight a b) x = 1/2 + Q (a*x/b) := by
  unfold marginalL channelWeight signWeight planeMix
  simp only [mul_one]
  rw [integral_sub (integrable_const _) ((shifted_sign_integrable (a*x) b).const_mul _),
    integral_const_mul,shifted_sign_expectation _ hb,integral_const,probReal_univ,one_smul,
    oddGaussianTail,standardG_tail_symmetry]
  ring

theorem sign_channel {a b : ℝ} (h : a^2+b^2 = 1) (hb : 0 < b) :
    gaussianChannel a b (signBase (1/2)) =
      standardG.withDensity (fun x => ENNReal.ofReal (1/2+Q (a*x/b))) := by
  have hp : ProjectedDensity id (signBase (1/2)) standardG (signWeight (1/2)) :=
    ⟨signWeight_meas _,signWeight_nonneg (by norm_num),Measure.map_id⟩
  have hn : ProjectedDensity id standardG standardG (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,by simp⟩
  have hr : MeasurePreserving (orthogonalPair h) (standardG.prod standardG)
      (standardG.prod standardG) := planeRotate_preserving h
  have hd : ProjectedDensity (planeRotate a b)
      ((signBase (1/2)).prod standardG) (standardG.prod standardG) (channelWeight a b) :=
    projectedDensity_transfer (measurable_id.prodMap measurable_id)
      (hp.prod hn measurable_id measurable_id) (orthogonalPair h) hr
  have hi : MemLp (channelWeight a b) 2 (standardG.prod standardG) := by
    refine MemLp.of_bound hd.1.aestronglyMeasurable 1.5 (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hd.2.1 _),channelWeight,mul_one]
    linarith [(signWeight_bound (by norm_num : |(1/2:ℝ)| ≤ 1/2) (planeMix a b p)).2]
  have hf := (projectedDensity_fst (planeRotate_meas a b) hd hi).2.2
  simp_rw [sign_channel_marginal a hb] at hf
  exact hf

end
end V8.RealModel
