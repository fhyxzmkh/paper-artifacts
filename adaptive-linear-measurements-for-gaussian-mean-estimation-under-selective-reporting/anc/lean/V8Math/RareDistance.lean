import V8Math.RareReference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem square_root_error {a p q w e : ℝ} (ha : 0 ≤ a) (hp : a ≤ p)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hh : q ≤ p + w*a + e) :
    √q-√p ≤ w*√a+√e := by
  have hn := ha.trans hp
  have hl : a ≤ √p*√a := by
    conv_lhs => rw [← Real.sq_sqrt ha,sq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (by positivity)
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  refine ⟨by positivity,hh.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left hl hw
  have hu : 0 ≤ √e*(w*√a+√p) := by positivity
  have hj : 0 ≤ w*(√p*√a) := by positivity
  nlinarith only [ht,hu,hj,Real.sq_sqrt he,Real.sq_sqrt hn,sq_nonneg (w*√a)]

theorem change_from_floor {a p q w e M : ℝ} (ha : 0 ≤ a) (hp : p ∈ Icc (0:ℝ) (1/2))
    (hq : q ∈ Icc (0:ℝ) (1/2)) (hw : 0 ≤ w) (he : 0 ≤ e) (hl : p ≤ q)
    (hM : p-a ≤ M) (ht : a ≤ p) (hh : q ≤ p + w*(p-a)+e) :
    bitDistance p q ≤ 4*(w^2*M+e) := by
  have hu := square_root_error (sub_nonneg.mpr ht) (sub_le_self _ ha) hw he hh
  have hr := pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hl)) hu 2
  have hi : (w*√(p-a)+√e)^2 ≤ 2*(w^2*M+e) := by
    have h : (w*√(p-a)+√e)^2 ≤ 2*((w*√(p-a))^2+(√e)^2) := by
      nlinarith [sq_nonneg (w*√(p-a)-√e)]
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht),Real.sq_sqrt he] at h
    exact h.trans (by gcongr)
  have hd := bitDistance_upper hp.1 hl (by linarith [hq.2])
  have hb := div_le_div_of_nonneg_left (sq_nonneg (√q-√p))
    (show (0:ℝ)<1/2 by norm_num) (show 1/2 ≤ 1-q by linarith [hq.2])
  linarith only [hd,hb,hr,hi]

namespace Encoder

variable {f : Encoder} {x y b u T a w : ℝ}

theorem floor_le (f : Encoder) (u x b : ℝ) :
    (f.base b).meanBit u ≤ f.referenceBit b u x := by
  rw [referenceBit]
  exact le_add_of_nonneg_right (mul_nonneg sqrt_half.1.le (f.excess_nonneg _ _))

theorem floor_upper (ht : 0 ≤ T) (h : |x-u| ≤ a) (hw : Real.exp (a*(T+a/2)) ≤ 1+w)
    (f : Encoder) (b : ℝ) :
    f.referenceBit b u x - (f.base b).meanBit u ≤
    (1+w)*(f.excess b).meanBit u + Q T := by
  rw [referenceBit,add_sub_cancel_left]
  exact (mul_le_of_le_one_left (f.excess_nonneg b x) sqrt_half.2).trans
    ((f.excess b).tilt ht h hw)

theorem reference_tilt (ht : 0 ≤ T) (h : |y-x| ≤ a)
    (hw : Real.exp (a*(T+a/2)) ≤ 1+w) (f : Encoder) (b u : ℝ) :
    f.referenceBit b u y ≤ f.referenceBit b u x +
      w*(f.referenceBit b u x - (f.base b).meanBit u)+Q T := by
  have he := mul_le_mul_of_nonneg_left ((f.excess b).tilt ht h hw) sqrt_half.1.le
  have hh := mul_le_of_le_one_left (Q_pos T).le sqrt_half.2
  unfold referenceBit
  linarith only [he,hh]

theorem reference_distance (hp : f.referenceBit b u x ∈ Icc (0:ℝ) (1/2))
    (hq : f.referenceBit b u y ∈ Icc (0:ℝ) (1/2))
    (ht : 0 ≤ T) (ha : 0 ≤ w) (hx : |x-u| ≤ a) (hy : |y-u| ≤ a) (hg : |y-x| ≤ a)
    (hw : Real.exp (a*(T+a/2)) ≤ 1+w) :
    bitDistance (f.referenceBit b u x) (f.referenceBit b u y) ≤
      4*(w^2*((1+w)*(f.excess b).meanBit u+Q T)+Q T) := by
  have h₀ : 0 ≤ (f.base b).meanBit u := ((f.base b).mean_range _).1
  rcases le_total (f.referenceBit b u x) (f.referenceBit b u y) with hl|hl
  · exact change_from_floor h₀ hp hq ha (Q_pos T).le hl
      (floor_upper ht hx hw f b) (f.floor_le _ _ _) (reference_tilt ht hg hw f b u)
  · rw [bitDistance_symm]
    rw [abs_sub_comm] at hg
    exact change_from_floor h₀ hq hp ha (Q_pos T).le hl
      (floor_upper ht hy hw f b) (f.floor_le _ _ _) (reference_tilt ht hg hw f b u)

end Encoder

end
end V8.RealModel
