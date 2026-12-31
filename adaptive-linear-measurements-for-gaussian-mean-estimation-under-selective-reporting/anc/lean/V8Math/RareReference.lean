import V8Math.WordFour

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

def referenceBit (f : Encoder) (b u x : ℝ) :=
  (f.base b).meanBit u+√3/2*(f.excess b).meanBit x

variable {f : Encoder} {x y u b T t h d : ℝ}

theorem sqrt_half : 0 < √(3:ℝ)/2 ∧ √(3:ℝ)/2 ≤ 1 :=
  ⟨by positivity,by rw [div_le_iff₀ (by norm_num),Real.sqrt_le_iff];norm_num⟩

theorem reference_range (hb : b ∈ Ioc (0:ℝ) 1)
    (hu : f.meanBit u < b/4) (hx : f.meanBit x < b/4) :
    f.referenceBit b u x ∈ Icc (0:ℝ) (1/2) := by
  have ha : 0 ≤ (f.base b).meanBit u := ((f.base b).mean_range _).1
  have hh : (f.base b).meanBit u ≤ f.meanBit u := by
    linarith only [f.mean_excess b u,f.excess_nonneg b u]
  have hk := f.excess_nonneg b x
  rw [referenceBit]
  exact ⟨add_nonneg ha (mul_nonneg sqrt_half.1.le hk),
    by linarith [hb.2,mul_le_of_le_one_left hk sqrt_half.2,f.excess_le b x]⟩

theorem reference_near (hb : b ∈ Ioc (0:ℝ) 1) (hy : f.meanBit y < b/4)
    (ht : 0 ≤ t) (hu : |u-y| ≤ d) (hd : Real.exp (d*(t+d/2)) ≤ 1.5)
    (hT : 0 ≤ T) (hx : |x-y| ≤ h) (hh : Real.exp (h*(T+h/2)) ≤ √3) :
    f.Near y (f.referenceBit b u x) (b*Q t+Q T) := by
  obtain ⟨hl,hr⟩ := f.split_endpoints hb.1 hy
  obtain ⟨he,hk⟩ := mean_sandwich (f := f.base b) ⟨hb.1.le,hb.2⟩
    (f.base_le hb.1.le) ht hu hd
  have h₁ := (f.excess b).tilt hT hx hh
  have h₂ := (f.excess b).tilt hT (show |y-x| ≤ h by rwa [abs_sub_comm]) hh
  have h₃ := mul_le_mul_of_nonneg_left h₁ sqrt_half.1.le
  rw [mul_add,← mul_assoc,show √(3:ℝ)/2 * √3 = 3/2 by rw [div_mul_eq_mul_div,← sq,Real.sq_sqrt (by norm_num)]] at h₃
  have h₄ := mul_le_of_le_one_left (Q_pos T).le sqrt_half.2
  rw [Near,referenceBit,hl,hr]
  constructor <;> linarith [Q_pos T]

theorem reference_hidden (hb : b ∈ Ioc (0:ℝ) 1) (hf : ∀ z ∈ Icc (-1:ℝ) 1, f.meanBit z < b/4)
    (ht : 0 ≤ t) (hd : Real.exp (d*(t+d/2)) ≤ 1.5)
    (hT : 0 ≤ T) (h₀ : 0 ≤ h) (hh : Real.exp (h*(T+h/2)) ≤ √3)
    (hu : u ∈ Icc (-1:ℝ) 1) (hx : |x-u|+h ≤ d) (ha : u-d ≥ -1) (hz : u+d ≤ 1) :
    f.Hidden x (f.referenceBit b u x) h (b*Q t+Q T) := by
  have hq : |x-u| ≤ d-h := by linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hq
  have hy : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm := reference_range hb (hf u hu) (hf x hy)
  have ha' : x-h ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz' : x+h ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  refine ⟨⟨hm.1,hm.2.trans (by norm_num)⟩,⟨ha',?_⟩,hz',?_⟩
  · exact reference_near hb (hf _ ha') ht (by rw [abs_le];constructor <;> linarith)
      hd hT (by rw [abs_le];constructor <;> linarith) hh
  · exact reference_near hb (hf _ hz') ht (by rw [abs_le];constructor <;> linarith)
      hd hT (by rw [abs_le];constructor <;> linarith) hh

end Encoder

end
end V8.RealModel
