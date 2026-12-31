import V8Math.ShiftEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

variable {x y b d T δ : ℝ} {f : Encoder}

theorem cut_empty (f : Encoder) (h : ∀ t, f.f t ≤ b) {z : ℝ} (hz : b ≤ coin z) :
    f.level z = ∅ := eq_empty_iff_forall_notMem.mpr (fun t => not_lt_of_ge ((h t).trans hz))

theorem mean_sandwich (hb : b ∈ Icc (0:ℝ) 1) (hf : ∀ t, f.f t ≤ b)
    (ht : 0 ≤ T) (h : |y-x| ≤ d) (hk : Real.exp (d*(T+d/2)) ≤ 1.5) :
    f.lower x - b*Q T ≤ f.meanBit y ∧ f.meanBit y ≤ f.upper x + b*Q T := by
  let S := {z | coin z < b}
  let err := S.indicator (fun _ => Q T)
  have hs : MeasurableSet S := measurableSet_lt coin_meas measurable_const
  have he : Integrable err uniformCoin := (integrable_const _).indicator hs
  have hi : (∫ z, err z ∂uniformCoin) = b*Q T := by
    rw [show err = S.indicator (fun _ => Q T) from rfl,integral_indicator_const _ hs,smul_eq_mul]
    rw [show uniformCoin.real S = b from coin_success b hb]
  let a := f.chance (gaussianReal x 1)
  let c := f.chance (gaussianReal y 1)
  have hh (z : ℝ) : eventLow (a z)-err z ≤ c z ∧ c z ≤ eventHigh (a z)+err z := by
    by_cases hz : z ∈ S
    · rw [show err z = Q T from indicator_of_mem hz _]
      exact event_sandwich ht h hk (f.level_meas z)
    · have h₀ := f.cut_empty hf (le_of_not_gt hz)
      simp [err,S,show ¬ coin z < b from hz,a,c,chance,h₀,eventLow,eventHigh]
      norm_num
  obtain ⟨il,el⟩ := f.lower_layer x
  obtain ⟨iu,eu⟩ := f.upper_layer x
  obtain ⟨ic,ec⟩ := f.chance_integral (gaussianReal y 1)
  have h₁ := integral_mono (il.sub he) ic (fun z => (hh z).1)
  have h₂ := integral_mono ic (iu.add he) (fun z => (hh z).2)
  simp only [Pi.sub_apply] at h₁
  simp only [Pi.add_apply] at h₂
  rw [integral_sub il he,hi,el,ec] at h₁
  rw [integral_add iu he,hi,eu,ec] at h₂
  exact ⟨h₁,h₂⟩

theorem midpoint_growth {a u : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
    (hx : f.meanBit x < b/4) (hy : f.meanBit y < b/4)
    (ho : f.upper x < f.lower y)
    (ha : (f.base b).meanBit u ≤ (f.base b).upper x + a)
    (hc : (f.base b).lower y - a ≤ (f.base b).meanBit u) :
    3*(f.excess b).meanBit x-4*a < (f.excess b).meanBit y := by
  rw [(f.split_endpoints hb.1 hx).2,(f.split_endpoints hb.1 hy).1] at ho
  linarith

theorem growth (hb : b ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hf : ∀ t ∈ Icc (-1:ℝ) 1, f.meanBit t < b/4)
    (ho : f.Rising δ) (hd : 0 < δ) (hxy : y-x ∈ Icc δ (2*δ))
    (ht : 0 ≤ T) (hk : Real.exp (δ*(T+δ/2)) ≤ 1.5) :
    3*(f.excess b).meanBit x-4*(b*Q T) < (f.excess b).meanBit y := by
  have hl : |(x+y)/2-x| ≤ δ := by rw [abs_le];constructor <;> linarith [hxy.1,hxy.2]
  have hu : |(x+y)/2-y| ≤ δ := by rw [abs_le];constructor <;> linarith [hxy.1,hxy.2]
  have h₁ := mean_sandwich (f := f.base b) ⟨hb.1.le,hb.2⟩ (f.base_le hb.1.le) ht hl hk
  have h₂ := mean_sandwich (f := f.base b) ⟨hb.1.le,hb.2⟩ (f.base_le hb.1.le) ht hu hk
  exact midpoint_growth hb (hf _ hx) (hf _ hy) (ho _ hx _ hy hxy.1) h₁.2 h₂.1

end Encoder

end
end V8.RealModel
