import V8Math.GaussianChange

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem integral_abs_change {X : Type} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f g : X → ℝ} {c : ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (h : ∀ x, |f x-g x| ≤ c) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ c := by
  rw [← integral_sub hf hg]
  have ht : Integrable (fun x => |f x-g x|) P := (hf.sub hg).abs
  have hh := integral_mono ht (integrable_const c) h
  rw [integral_const,probReal_univ,one_smul] at hh
  exact abs_integral_le_integral_abs.trans hh

namespace Encoder

def peakNN : NNReal := ⟨stdPeak,by linarith [peak_interval.1]⟩

theorem mean_lipschitz (f : Encoder) : LipschitzWith peakNN f.meanBit := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,meanBit,meanBit,← (f.chance_integral _).2,
    ← (f.chance_integral (gaussianReal y 1)).2]
  exact integral_abs_change (f.chance_integral _).1 (f.chance_integral _).1
    (fun z => event_change y x (f.level_meas z))

theorem spread_lipschitz (f : Encoder) : LipschitzWith peakNN f.spread := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,spread,spread,← (f.deviation_layer _).2,
    ← (f.deviation_layer (gaussianReal y 1)).2]
  apply integral_abs_change (f.deviation_layer _).1 (f.deviation_layer _).1
  intro z
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · exact event_change y x (f.level_meas z)
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact event_change y x (f.level_meas z)

theorem lower_cont (f : Encoder) : Continuous f.lower :=
  f.mean_lipschitz.continuous.sub (continuous_const.mul f.spread_lipschitz.continuous)

theorem upper_cont (f : Encoder) : Continuous f.upper :=
  f.mean_lipschitz.continuous.add (continuous_const.mul f.spread_lipschitz.continuous)

def flip (f : Encoder) : Encoder where
  f x := 1-f.f x
  meas := measurable_const.sub f.meas
  valid x := ⟨sub_nonneg.mpr (f.valid x).2,sub_le_self _ (f.valid x).1⟩

def rev (f : Encoder) : Encoder where
  f x := f.f (-x)
  meas := f.meas.comp measurable_neg
  valid _ := f.valid _

theorem flip_range (f : Encoder) (x ε p : ℝ) :
    p ∈ bitRange x ε f.flip.f ↔ 1-p ∈ bitRange x ε f.f := by
  have he (P : Measure ℝ) [IsProbabilityMeasure P] :
      (∫ z, f.flip.f z ∂P) = 1 - ∫ z, f.f z ∂P := by
    change (∫ z, 1 - f.f z ∂P) = _
    rw [integral_sub (integrable_const _) (f.integrable _),integral_const,probReal_univ,one_smul]
  constructor
  · rintro ⟨P,hP,rfl⟩
    let _ := hP.1
    exact ⟨P,hP,by rw [he,sub_sub_cancel]⟩
  · rintro ⟨P,hP,h⟩
    let _ := hP.1
    exact ⟨P,hP,by rw [he,← h,sub_sub_cancel]⟩

theorem rev_range (f : Encoder) (x ε p : ℝ) :
    p ∈ bitRange x ε f.rev.f ↔ p ∈ bitRange (-x) ε f.f := by
  constructor
  · rintro ⟨P,hP,h⟩
    exact ⟨_,hP.reflect,by rw [integral_map measurable_neg.aemeasurable
      f.meas.aestronglyMeasurable];exact h⟩
  · rintro ⟨P,hP,h⟩
    have hh := hP.reflect
    rw [neg_neg] at hh
    refine ⟨_,hh,?_⟩
    rw [integral_map measurable_neg.aemeasurable f.rev.meas.aestronglyMeasurable]
    simpa only [rev,neg_neg] using h

end Encoder

end
end V8.RealModel
