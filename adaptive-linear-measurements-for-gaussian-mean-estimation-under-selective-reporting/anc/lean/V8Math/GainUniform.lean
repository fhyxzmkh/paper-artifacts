import V8Math.UniformCDF
import V8Math.PairSigns
import V8Math.SignSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def foldUnit (u : ℝ) := |2*u-1|

theorem fold_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : foldUnit u ∈ Icc (0:ℝ) 1 := by
  have ht := abs_le.mpr (show -1 ≤ 2*u-1 ∧ 2*u-1 ≤ 1 by constructor <;> linarith [hu.1,hu.2])
  exact ⟨abs_nonneg _,ht⟩

theorem fold_uniform : MeasurePreserving foldUnit unitSegment unitSegment := by
  have fold_uniform_meas : Measurable foldUnit := by unfold foldUnit;fun_prop
  refine unitSegment_preserving fold_uniform_meas
    (segment_mem.mono (fun _ hx => fold_mem hx)) ?_
  intro u hu
  have h : (foldUnit ⁻¹' Iic u) ∩ Icc 0 1 = Icc ((1-u)/2) ((1+u)/2) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Iic,foldUnit,abs_le,mem_Icc]
    have := hu.2
    grind
  rw [unitSegment,Measure.restrict_apply (fold_uniform_meas measurableSet_Iic),h,Real.volume_Icc,
    show (1+u)/2-(1-u)/2 = u by ring]

theorem oddGaussian_cdf (x : ℝ) : oddGaussianTail x = 2*cdf standardG x-1 := by
  have he : 1-cdf standardG x = Q x := by
    rw [← (gaussian_full 0 (v := 1) zero_lt_one).tail,real_tail,sub_zero]
  rw [oddGaussianTail,standardG_tail_symmetry]
  linarith

theorem absolute_tail_uniform :
    MeasurePreserving (fun v => |oddGaussianTail v|) standardG unitSegment := by
  have h : (fun v => |oddGaussianTail v|) = foldUnit ∘ cdf standardG := by
    funext v
    rw [oddGaussian_cdf]
    rfl
  rw [h]
  exact fold_uniform.comp (gaussian_full 0 (v := 1) zero_lt_one).uniform

theorem absolute_pairQ_uniform :
    MeasurePreserving (fun v => |pairQ v|) standardG unitSegment :=
  fold_uniform.comp absolute_tail_uniform

def splitGain (v : ℝ) := 4*|oddGaussianTail v| * (1-|oddGaussianTail v|)

theorem splitGain_formula (v : ℝ) : splitGain v = 1-|pairQ v| ^2 := by
  rw [splitGain,sq_abs,pairQ]
  ring

theorem splitGain_nonneg (v : ℝ) : 0 ≤ splitGain v :=
  mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sub_nonneg.mpr (oddGaussianTail_bound v))

theorem splitGain_event (v : ℝ) : signVariance < splitGain v ↔ |pairQ v| < capBiasUnit := by
  rw [splitGain_formula,signVariance,sub_lt_sub_iff_left]
  exact sq_lt_sq₀ (abs_nonneg _) biasUnit_pos.le

end
end V8.RealModel
