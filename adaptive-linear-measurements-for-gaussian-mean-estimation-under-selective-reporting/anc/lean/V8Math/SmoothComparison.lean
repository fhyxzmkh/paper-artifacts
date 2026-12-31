import V8Math.SmoothCoupling
import V8Math.TravelGaussian

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {v : NNReal} {g : ℝ → ℝ} {Q : Measure ℝ} {s μ ε : ℝ}
    {S : Type} [MeasurableSpace S] {N n l : ℕ}

theorem obs_prob (v : NNReal) (θ s : ℝ) (mg : Measurable g) :
    IsProbabilityMeasure (smoothedObservation v θ s g) := by
  rw [smoothedObservation_eq]
  exact smoothLaw_prob _ _ _ _ mg

theorem smooth_ac (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q)
    (hb : InBand μ ε Q) (hv : 0 < v) (θ s : ℝ) :
    smoothedObservation v θ s g ≪ smoothedObservation v θ s 0 := by
  let _ := hb.1
  have hq : Q ≪ gaussianReal 0 v :=
    hb.ac_standard.trans ((gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussian_ac_right _ hv))
  rw [smooth_coupling hg,smooth_ref]
  exact ((hq.prod (Measure.AbsolutelyContinuous.refl standardG)).map
    (planeMix_meas _ _)).map (measurable_id'.add_const _)

theorem LinearPolicy.iidLaw_ac (d : LinearPolicy (Fin N) n S) (P : Measure S)
    [IsProbabilityMeasure P] {A G : Measure ℝ} [IsProbabilityMeasure A] [IsProbabilityMeasure G]
    (h : A ≪ G) : d.iidLaw P A ≪ d.iidLaw P G :=
  ((Measure.AbsolutelyContinuous.refl P).prod (copies_ac h N)).map d.transcript_meas

theorem smooth_compare (d : LinearPolicy (Fin N) n S) (P : Measure S)
    [IsProbabilityMeasure P] (θ : ℝ) (hd : d.InBatches l)
    (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q)
    (mg : Measurable g) (hb : InBand μ ε Q) (hz : (∫ x, x ∂Q) = 0)
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : 1/2 ≤ (v:ℝ)) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    InBand (θ+√(1-s^2)*μ) ε (smoothedObservation v θ s g) ∧
    d.iidLaw P (smoothedObservation v θ s g) ≪ d.iidLaw P (smoothedObservation v θ s 0) ∧
    klDiv (d.iidLaw P (smoothedObservation v θ s 0)) (d.iidLaw P (smoothedObservation v θ s g)) ≤
      adaptiveCost n N l v s g := by
  let _ := hb.1
  let _ := obs_prob v θ s mg
  let _ := obs_prob v θ s (show Measurable (0 : ℝ → ℝ) from measurable_const)
  have hp : 0 < v := by exact_mod_cast (by linarith : (0:ℝ) < v)
  have hi := hg.integrable_comp_of_integrable ((hb.second he.2).integrable (by norm_num))
  have ht := integral_map hg.aemeasurable measurable_id'.aestronglyMeasurable
  rw [hg.map_eq,hz] at ht
  refine ⟨smooth_band hg hb he (by nlinarith [hs.1,hs.2]) _,
    d.iidLaw_ac P (smooth_ac hg hb hp _ _),?_⟩
  have hh := paper_adapt (batches := l+1) d P θ hv hs.1 hs.2 (Nat.succ_pos _) hd mg hi ht.symm
  rw [Fintype.card_fin] at hh
  exact hh

end
end V8.RealModel
