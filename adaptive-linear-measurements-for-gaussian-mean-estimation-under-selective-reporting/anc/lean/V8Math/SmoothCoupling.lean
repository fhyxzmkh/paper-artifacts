import V8Math.ChannelBand
import V8Math.BudgetWeight
import V8Math.RankEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {v : NNReal} {g : ℝ → ℝ} {Q : Measure ℝ} {s μ ε : ℝ}

def reverseShift (g : ℝ → ℝ) (x : ℝ) := -g (-x)

theorem reverseShift_meas (mg : Measurable g) : Measurable (reverseShift g) :=
  (mg.comp measurable_neg).neg

theorem gaussian_flip (v : NNReal) :
    MeasurePreserving (fun x => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
  ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩

theorem reverseShift_preserving
    (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q) :
    MeasurePreserving (fun x => x+reverseShift g x) (gaussianReal 0 v) (Q.map (fun x => -x)) := by
  have hn : MeasurePreserving (fun x => -x) Q (Q.map (fun x => -x)) := ⟨measurable_neg,rfl⟩
  have he : (fun x => x+reverseShift g x) =
      (fun x => -x) ∘ ((fun x => x+g x) ∘ (fun x => -x)) := by
    funext x
    simp [reverseShift,add_comm]
  rw [he]
  exact hn.comp (hg.comp (gaussian_flip v))

theorem reverseShift_cost (mg : Measurable g) (n N l : ℕ) (v : NNReal) (s : ℝ) :
    adaptiveCost n N l v s (reverseShift g) = adaptiveCost n N l v s g := by
  have hs := (gaussian_flip v).lintegral_comp (mg.pow_const (2:ℕ)).ennreal_ofReal
  have hw := (gaussian_flip v).lintegral_comp (weightedSquare_meas l mg).ennreal_ofReal
  simp only [adaptiveCost,weightedSquare,reverseShift,neg_sq,abs_neg] at *
  rw [hs,hw]

theorem smooth_coupling (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q)
    (θ s : ℝ) :
    smoothedObservation v θ s g =
      (gaussianChannel (√(1-s^2)) s Q).map (fun x => x+θ) := by
  have h := Measure.map_prod_map (gaussianReal 0 v) standardG hg.measurable measurable_id
  rw [Measure.map_id,hg.map_eq] at h
  rw [gaussianChannel,h,Measure.map_map (planeMix_meas _ _)
    (hg.measurable.prodMap measurable_id),Measure.map_map (measurable_id'.add_const _)
    ((planeMix_meas _ _).comp (hg.measurable.prodMap measurable_id))]
  unfold smoothedObservation
  congr 1
  funext x
  change θ+√(1-s^2)*(x.1+g x.1)+s*x.2 = √(1-s^2)*(x.1+g x.1)+s*x.2+θ
  ring

theorem smooth_ref (v : NNReal) (θ s : ℝ) :
    smoothedObservation v θ s 0 =
      (gaussianChannel (√(1-s^2)) s (gaussianReal 0 v)).map (fun x => x+θ) :=
  smooth_coupling (g := 0) (by simpa using! MeasurePreserving.id (gaussianReal 0 v)) _ _

theorem smooth_band (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q)
    (hb : InBand μ ε Q) (he : ε ∈ Ioc (0:ℝ) 1) (hs : s^2 ≤ 1) (θ : ℝ) :
    InBand (θ+√(1-s^2)*μ) ε (smoothedObservation v θ s g) := by
  have hr : √(1-s^2)^2+s^2 = 1 := by rw [sq_sqrt (sub_nonneg.mpr hs)];ring
  rw [smooth_coupling hg,add_comm θ]
  exact (hb.channel he hr).translate θ

end
end V8.RealModel
