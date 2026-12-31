import V8Math.BandOrigin
import V8Math.SignChannel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ε μ a b : ℝ} {h : ℝ → ℝ} {P : Measure ℝ}

def mixWeight (a b ε : ℝ) (h : ℝ → ℝ) (z : ℝ × ℝ) :=
  shapeWeight ε h (planeMix a b z) * 1

theorem mix_range (hh : BandShape h) (he : 0 ≤ ε) (a b : ℝ) (z : ℝ × ℝ) :
    mixWeight a b ε h z ∈ Icc (1-ε) (1+ε) := by
  rw [mixWeight,mul_one]
  exact hh.range he _

theorem mix_band (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1)
    (hs : a^2+b^2 = 1) :
    InBand 0 ε (gaussianChannel a b (shapeLaw ε h)) := by
  let _ := hh.prob he
  have hp : ProjectedDensity id (shapeLaw ε h) standardG (shapeWeight ε h) :=
    ⟨hh.weightMeas ε,hh.nonneg he,Measure.map_id⟩
  have hn : ProjectedDensity id standardG standardG (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,by simp⟩
  have hr : MeasurePreserving (orthogonalPair hs) (standardG.prod standardG)
      (standardG.prod standardG) := planeRotate_preserving hs
  have hd : ProjectedDensity (planeRotate a b)
      ((shapeLaw ε h).prod standardG) (standardG.prod standardG) (mixWeight a b ε h) :=
    projectedDensity_transfer (measurable_id.prodMap measurable_id)
      (hp.prod hn measurable_id measurable_id) (orthogonalPair hs) hr
  have hb (z : ℝ × ℝ) : ‖mixWeight a b ε h z‖ ≤ 1+ε :=
    (Real.norm_of_nonneg (hd.2.1 _)).le.trans (mix_range hh he.1 a b z).2
  have hi := MemLp.of_bound (p := 2) (μ := standardG.prod standardG)
    hd.1.aestronglyMeasurable (1+ε) (ae_of_all _ hb)
  have hf := projectedDensity_fst (planeRotate_meas a b) hd hi
  refine ⟨inferInstance,marginalL (mixWeight a b ε h),hf.1,ae_of_all _ (fun x => ?_),hf.2.2⟩
  have hj : Integrable (fun y => mixWeight a b ε h (x,y)) standardG :=
    Integrable.of_bound (hd.1.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
      (1+ε) (ae_of_all _ fun y => hb (x,y))
  have hl := integral_mono (integrable_const (1-ε)) hj (fun y => (mix_range hh he.1 a b (x,y)).1)
  have hu := integral_mono hj (integrable_const (1+ε)) (fun y => (mix_range hh he.1 a b (x,y)).2)
  rw [integral_const,probReal_univ,one_smul] at hl hu
  exact ⟨hl,hu⟩

theorem InBand.channel (hp : InBand μ ε P) (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : a^2+b^2 = 1) : InBand (a*μ) ε (gaussianChannel a b P) := by
  obtain ⟨h,hh,hc⟩ := hp.center_shape he.1 he.2
  have ht := (mix_band hh ⟨he.1.le,he.2⟩ hs).translate (a*μ)
  have hP : (shapeLaw ε h).map (fun x => x+μ) = P := by
    rw [← hc.map_eq,Measure.map_map (measurable_id'.add_const _) hc.measurable,
      show (fun x => x+μ) ∘ (fun x => x-μ) = id by funext x;simp,Measure.map_id]
  rwa [zero_add,← channel_shift,hP] at ht

end
end V8.RealModel
