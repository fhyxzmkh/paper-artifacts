import V8Math.ProjectedColumn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 250000

namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

def projectedThresholdSet (p : I → ℝ) (t : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => t ≤ p i

theorem projected_threshold_count_eq (p : I → ℝ) (t : ℝ) :
    ((projectedThresholdSet p t).card:ℝ) = ∑ i, (Iic (p i)).indicator (fun _ => (1:ℝ)) t := by
  classical
  unfold projectedThresholdSet
  simp_rw [indicator_apply,mem_Iic,← Finset.sum_filter]
  simp

theorem projected_threshold_count_measurable (p : I → ℝ) :
    Measurable (fun t => ((projectedThresholdSet p t).card:ℝ)) := by
  simp_rw [projected_threshold_count_eq]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Iic


theorem projected_integral_cutoff {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ t, (Iic q).indicator f t ∂volume.restrict (Ioc (0:ℝ) 1)) =
      ∫ t in (0:ℝ)..q, f t := by
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le hq.1]
  have hset : Iic q ∩ Ioc (0:ℝ) 1 = Ioc 0 q := by
    ext x
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,⟨h.1,h.2.trans hq.2⟩⟩
  rw [hset]

theorem projected_threshold_mass {p : I → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, ((projectedThresholdSet p t).card:ℝ)) = ∑ i, p i := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [projected_threshold_count_eq]
  have hi (i : I) : Integrable ((Iic (p i)).indicator (fun _ : ℝ => (1:ℝ)))
      (volume.restrict (Ioc (0:ℝ) 1)) := by
    exact (integrable_const _).indicator measurableSet_Iic
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projected_integral_cutoff (hp i),intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

/-- Integrating the square root of the active column count costs at most the square root of m. -/
theorem projected_threshold_sqrt_mass {p : I → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, √((projectedThresholdSet p t).card:ℝ)) ≤ √(∑ i, p i) := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let count (t : ℝ) := ((projectedThresholdSet p t).card:ℝ)
  let f (t : ℝ) := √(count t)
  have hf (t : ℝ) : f t^2 = count t := sq_sqrt (Nat.cast_nonneg _)
  have hν : ν.real Set.univ = 1 := by
    simp [ν,Measure.real,Real.volume_Ioc]
  have hfm : Measurable f := Real.continuous_sqrt.measurable.comp (projected_threshold_count_measurable p)
  have hbound (t : ℝ) : ‖f t‖ ≤ √(Fintype.card I:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    unfold count
    exact sqrt_le_sqrt (by exact_mod_cast (Finset.card_le_univ (projectedThresholdSet p t)))
  have hLp : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hbound)
  have h := integral_cauchy hLp (memLp_const (1:ℝ))
  change |∫ t, f t*1 ∂ν| ≤ √(∫ t, f t^2 ∂ν)*√(∫ _ : ℝ, (1:ℝ)^2 ∂ν) at h
  simp only [mul_one,one_pow,integral_const,hν,one_smul,sqrt_one] at h
  simp only [hf] at h
  have hmass : (∫ t, count t ∂ν) = ∑ i, p i := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using projected_threshold_mass hp
  rw [hmass] at h
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (le_abs_self _).trans h

end
end V8.RealModel
