import V8Math.MillionPrivate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

def base (f : Encoder) (b : ℝ) : Encoder where
  f x := min (f.f x) (max 0 b)
  meas := f.meas.min measurable_const
  valid x := ⟨le_min (f.valid x).1 (le_max_left _ _),(min_le_left _ _).trans (f.valid x).2⟩

def excess (f : Encoder) (b : ℝ) : Encoder where
  f x := f.f x-(f.base b).f x
  meas := f.meas.sub (f.base b).meas
  valid x := ⟨sub_nonneg.mpr (min_le_left _ _),
    (sub_le_self _ ((f.base b).valid x).1).trans (f.valid x).2⟩

theorem base_le (f : Encoder) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : (f.base b).f x ≤ b :=
  (min_le_right _ _).trans_eq (max_eq_right hb)

theorem excess_eq (f : Encoder) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    (f.excess b).f x = max (f.f x-b) 0 := by
  simp only [excess,base,max_eq_right hb,min_def,max_def]
  split_ifs <;> linarith

theorem mean_excess (f : Encoder) (b x : ℝ) :
    (f.excess b).meanBit x = f.meanBit x-(f.base b).meanBit x :=
  integral_sub (f.integrable _) ((f.base b).integrable _)

theorem excess_le (f : Encoder) (b x : ℝ) :
    (f.excess b).meanBit x ≤ f.meanBit x := by
  rw [mean_excess]
  exact sub_le_self _ ((f.base b).mean_range _).1

theorem excess_nonneg (f : Encoder) (b x : ℝ) : 0 ≤ (f.excess b).meanBit x :=
  ((f.excess b).mean_range _).1

theorem chance_small (f : Encoder) {a x b : ℝ} (hb : 0 < b)
    (hf : f.meanBit x < b/4) (ha : b ≤ a) :
    (gaussianReal x 1).real {y | a ≤ f.f y} < 1/2 := by
  let P := gaussianReal x 1
  let E := {y | a ≤ f.f y}
  have he : MeasurableSet E := measurableSet_le measurable_const f.meas
  have hh : (∫ y, E.indicator (fun _ => b) y ∂P) ≤ ∫ y, f.f y ∂P := by
    apply integral_mono ((integrable_const _).indicator he) (f.integrable _)
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      exact ha.trans hy
    · rw [indicator_of_notMem hy]
      exact (f.valid y).1
  rw [integral_indicator_const _ he,smul_eq_mul] at hh
  change P.real E * b ≤ f.meanBit x at hh
  apply lt_of_mul_lt_mul_right _ hb.le
  change P.real E*b < 1/2*b
  linarith

theorem median_below (f : Encoder) {m x b : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4)
    (hm : (gaussianReal x 1).real {y | f.f y < m} ≤ 1/2) : m < b := by
  by_contra! hh
  have he : {y | m ≤ f.f y} = {y | f.f y < m}ᶜ := by ext;simp
  have ha := f.chance_small hb hf hh
  rw [he,measureReal_compl (measurableSet_lt f.meas measurable_const),probReal_univ] at ha
  linarith

theorem base_median (f : Encoder) {m x b : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4)
    (hl : (gaussianReal x 1).real {y | f.f y < m} ≤ 1/2)
    (hr : (gaussianReal x 1).real {y | m < f.f y} ≤ 1/2) :
    (gaussianReal x 1).real {y | (f.base b).f y < m} ≤ 1/2 ∧
    (gaussianReal x 1).real {y | m < (f.base b).f y} ≤ 1/2 := by
  have hh := f.median_below hb hf hl
  simpa only [base,max_eq_right hb.le,min_lt_iff,lt_min_iff,
    not_lt.mpr hh.le,hh,or_false,and_true] using! And.intro hl hr

end Encoder

end
end V8.RealModel
