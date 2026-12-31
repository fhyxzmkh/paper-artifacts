import V8Math.ScreenGridGaussHorner
import V8Math.QuadGrid

open Real MeasureTheory Set
open scoped BigOperators Real
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1250000
namespace V8.RealModel
noncomputable section
namespace QuadCheck

private theorem short_area_remainder (degree : ℕ) {x a δ : ℝ} (hx : 0 ≤ x)
    (ha : x^2/2 ≤ a) (han : a ≤ degree+1) (hd : mon a degree ≤ δ) :
    |area x-x*series 2 (-x^2/2) degree| ≤ δ*x := by
  apply area_error_general hx
  intro y hy
  have hey := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans ha
  rw [bell,series_zero,neg_div]
  have hh := mon_remainder (n:=degree) (by positivity : 0 ≤ y^2/2) (hey.trans han)
  refine hh.trans (_root_.le_trans ?_ hd)
  unfold mon
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hey _) (by positivity)

private theorem mon_short_small : mon (25/2) 73 ≤ (1:ℝ)/10^24 := by
  have h : (25:ℕ)^73*10^24 ≤ 2^73*Nat.factorial 73 := by decide +kernel
  unfold mon
  rw [div_pow,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem mon_short_large : mon (81/2) 160 ≤ (1:ℝ)/10^24 := by
  have h : (81:ℕ)^160*10^24 ≤ 2^160*Nat.factorial 160 := by decide +kernel
  unfold mon
  rw [div_pow,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private def shortPoint (degree x : ℕ) : Box :=
  let z := shortHorner degree 2 (x^2) degree
  Box.point ((z.1:ℤ)-z.2)

private theorem shortPoint_holds (degree x : ℕ) :
    (shortPoint degree x).Holds (ungrid (shortHorner degree 2 (x^2) degree)) := by
  let z := shortHorner degree 2 (x^2) degree
  simpa only [shortPoint,Int.cast_sub,Int.cast_natCast,ungrid] using point_holds ((z.1:ℤ)-z.2)

private def shortTail (degree : ℕ) (i : ℤ) : Box :=
  (frac 1 2-bias.divNat 2 * Box.point i * shortPoint degree i.natAbs).widen (10^78)

private theorem shortTail_holds {i : ℤ} (hi : 0 ≤ i) (hi' : i.natAbs ≤ 9*S)
    (degree : ℕ)
    (hExp : (i:ℝ)^2/S^2/2 ≤ degree+1)
    (hErr : mon ((i:ℝ)^2/S^2/2) degree ≤ (1:ℝ)/10^24) :
    (shortTail degree i).Holds (Q (i/S)) := by
  let x := (i:ℝ)/S
  let h := shortHorner degree 2 (i.natAbs^2) degree
  have hc : (i.natAbs:ℝ)=(i:ℝ) := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hi]
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hi) grid_pos.le
  have hI : (i:ℝ) ≤ 9*S := by rw [← hc]; exact_mod_cast hi'
  have hxB : x ≤ 9 := (div_le_iff₀ grid_pos).2 hI
  have hArg : arg i.natAbs = -(x^2)/2 := by rw [arg,hc]
  have hExp' : x^2/2 ≤ degree+1 := by
    have he : x^2/2 = (i:ℝ)^2/S^2/2 := by rw [show x=(i:ℝ)/S from rfl,div_pow]
    rwa [he]
  have hErr' : mon (x^2/2) degree ≤ 1/10^24 := by
    have he : x^2/2 = (i:ℝ)^2/S^2/2 := by rw [show x=(i:ℝ)/S from rfl,div_pow]
    rwa [he]
  have hA := short_area_remainder degree hx (le_rfl : x^2/2 ≤ x^2/2) hExp' hErr'
  have hH := shortHorner_error degree 2 (hi'.trans (Nat.mul_le_mul_right S (by decide : 9 ≤ 12)))
  rw [hArg,abs_sub_comm] at hH
  have hh : |area x-x*ungrid h| ≤ (1/10^24)*x+(1/10^64)*x := by
    calc
      _ ≤ |area x-x*series 2 (-(x^2)/2) degree|+|x*series 2 (-(x^2)/2) degree-x*ungrid h| :=
        abs_sub_le _ _ _
      _ ≤ _ := by
        apply add_le_add hA
        rw [← mul_sub,abs_mul,abs_of_nonneg hx,mul_comm]
        exact mul_le_mul_of_nonneg_right hH.le hx
  have hB : 0 ≤ capBiasUnit/2 ∧ capBiasUnit/2 ≤ 1 :=
    ⟨by have := biasUnit_pos; positivity,by linarith only [biasUnit_upper]⟩
  have hp := half_holds.sub ((half_bias.mul (point_holds i)).mul (shortPoint_holds degree i.natAbs))
  unfold shortTail
  apply hp.widen
  have he : Q x-((1:ℝ)/2-capBiasUnit/2*x*ungrid h) =
      -(capBiasUnit/2)*(area x-x*ungrid h) := by
    unfold area
    field_simp [biasUnit_pos.ne']
    ring
  change |Q x-((1:ℝ)/2-capBiasUnit/2*x*ungrid h)| ≤ _
  rw [he,abs_mul,abs_neg,abs_of_nonneg hB.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hB.2).trans (hh.trans ?_)
  norm_num [S]
  linarith only [hxB]

def fastQAt (i : ℤ) : Box :=
  if 0 ≤ i ∧ i.natAbs ≤ 9*S then
    shortTail (if i.natAbs ≤ 5*S then 73 else 160) i
  else QAt i

theorem fastQAt_holds (i : ℤ) : (fastQAt i).Holds (Q (i/S)) := by
  unfold fastQAt
  split_ifs with h hsmall
  · have hi : (i.natAbs:ℝ) ≤ 5*S := by exact_mod_cast hsmall
    have hCast : (i.natAbs:ℝ) = (i:ℝ) := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg h.1]
    have hx : (i:ℝ)/S ≤ 5 := (div_le_iff₀ grid_pos).2 (hCast ▸ hi)
    have hx0 : 0 ≤ (i:ℝ)/S := div_nonneg (by exact_mod_cast h.1) grid_pos.le
    have hx' : (i:ℝ)^2/S^2/2 ≤ 25/2 := by
      rw [← div_pow]
      linarith only [pow_le_pow_left₀ hx0 hx 2]
    apply shortTail_holds h.1 h.2 73 (hx'.trans (by norm_num))
    refine (_root_.le_trans ?_ mon_short_small)
    unfold mon
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx' _) (by positivity)
  · have hi : (i.natAbs:ℝ) ≤ 9*S := by exact_mod_cast h.2
    have hCast : (i.natAbs:ℝ) = (i:ℝ) := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg h.1]
    have hx : (i:ℝ)/S ≤ 9 := (div_le_iff₀ grid_pos).2 (hCast ▸ hi)
    have hx0 : 0 ≤ (i:ℝ)/S := div_nonneg (by exact_mod_cast h.1) grid_pos.le
    have hx' : (i:ℝ)^2/S^2/2 ≤ 81/2 := by
      rw [← div_pow]
      linarith only [pow_le_pow_left₀ hx0 hx 2]
    apply shortTail_holds h.1 h.2 160 (hx'.trans (by norm_num))
    refine (_root_.le_trans ?_ mon_short_large)
    unfold mon
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx' _) (by positivity)
  · exact QAt_holds i

end QuadCheck
end
end V8.RealModel