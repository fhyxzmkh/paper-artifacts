import V8Math.TravelGaussian
import V8Math.TailLogOdds
import V8Math.LatentRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {μ ε : ℝ} {v : NNReal} {R : Measure ℝ}

theorem gaussian_scale_tail (hv : 0 < v) (w : ℝ) :
    (gaussianReal 0 v).real (Ioi w) = Q (w/√(v:ℝ)) := by
  have hs : 0 < √(v:ℝ) := by positivity
  have h : (fun x => √(v:ℝ)*x) ⁻¹' Ioi w = Ioi (w/√(v:ℝ)) := by
    ext x
    simp only [mem_preimage,mem_Ioi,div_lt_iff₀ hs,mul_comm]
  rw [Measure.real_def,← (standard_scale v).map_eq,Measure.map_apply
    (standard_scale v).measurable measurableSet_Ioi,h,← Measure.real_def]
  unfold standardG
  rw [real_tail,sub_zero]

theorem gaussian_scale_left (hv : 0 < v) (w : ℝ) :
    (gaussianReal 0 v).real (Iic w) = Q (-(w/√(v:ℝ))) := by
  rw [standardG_tail_symmetry,← gaussian_scale_tail hv,← compl_Ioi,
    measureReal_compl measurableSet_Ioi,probReal_univ]

theorem gaussian_left_tail (μ t : ℝ) :
    (gaussianReal μ 1).real (Iic t) = Q (-(t-μ)) := by
  rw [standardG_tail_symmetry,← real_tail,← compl_Ioi,
    measureReal_compl measurableSet_Ioi,probReal_univ]

theorem InBand.transport_distance (hr : InBand μ ε R) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hv : 0 < v) (w : ℝ) :
    |transportMap (gaussianReal 0 v) R w-μ-w/√(v:ℝ)| ≤ 4*ε := by
  let _ := hr.1
  have hf := hr.full (by linarith [he.2])
  have hg := gaussian_full 0 hv
  let y := transportMap (gaussianReal 0 v) R w
  have ht := band_event he.2 hr (measurableSet_Ioi (a := y))
  have hs := band_event he.2 hr (measurableSet_Iic (a := y))
  unfold y at ht hs
  rw [hg.tail_match hf,gaussian_scale_tail hv,real_tail] at ht
  rw [← cdf_eq_real R,hg.value hf,cdf_eq_real,gaussian_scale_left hv,gaussian_left_tail] at hs
  exact tail_band_distance he ht hs

end
end V8.RealModel
