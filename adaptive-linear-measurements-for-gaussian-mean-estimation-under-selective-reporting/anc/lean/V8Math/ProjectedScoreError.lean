import V8Math.ProjectedLogRatio
import V8Math.ProjectedGainCoordinates

open Real Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section

theorem projected_artanh_error {r z : ℝ} (hr : |r| ≤ z) (hz : z < 1) :
    |artanh r-r| ≤ z^3/(1-z^2) := by
  have hz0 := (abs_nonneg r).trans hr
  have hzp : 0 < 1-z^2 := sub_pos.mpr
    ((sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz0]))
  let f (u : ℝ) := artanh u-u
  have hd (u : ℝ) (hu : u ∈ Icc (-z) z) :
      HasDerivAt f (u^2/(1-u^2)) u := by
    have hio : u ∈ Ioo (-1:ℝ) 1 :=
      ⟨by linarith only [hu.1,hz], by linarith only [hu.2,hz]⟩
    have hu0 : 0 < 1-u^2 := sub_pos.mpr
      ((sq_lt_one_iff_abs_lt_one u).mpr (abs_lt.mpr hio))
    have h := (projected_artanh_deriv hio).sub (hasDerivAt_id u)
    convert h using 1
    · rfl
    · field_simp [hu0.ne']
      ring
  have hb (u : ℝ) (hu : u ∈ Icc (-z) z) : ‖u^2/(1-u^2)‖ ≤ z^2/(1-z^2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 2
    rw [sq_abs] at hsq
    have hu0 : 0 < 1-u^2 := hzp.trans_le (sub_le_sub_left hsq 1)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hu0.le)]
    exact (div_le_div_of_nonneg_right hsq hu0.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hzp (sub_le_sub_left hsq 1))
  have h := (convex_Icc (-z) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hb
    ⟨by linarith only [hz0],hz0⟩ (abs_le.mp hr)
  have h0 : f 0 = 0 := by simp [f,Real.artanh]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,h0,sub_zero,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hr (div_nonneg (sq_nonneg _) hzp.le)).trans_eq
    (by ring))

namespace TailBridge

def projectedScoreCentralRadius (b : TailBridge) := b.k 1*b.t/4

def projectedScoreError (b : TailBridge) :=
  b.dMax+(b.kMax-b.k 1)*b.t/4+
    b.projectedScoreCentralRadius*(b.dMax+b.projectedScoreCentralRadius)+
    b.projectedScoreCentralRadius^3/(1-b.projectedScoreCentralRadius^2)

private theorem projected_inverse_difference {A W : ℝ} (hA : 1 ≤ A) (hW : 1 ≤ W) :
    |1/A-1/W| ≤ |W-A| := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  rw [show 1/A-1/W = (W-A)/(A*W) by field_simp [hA0.ne',hW0.ne']]
  rw [abs_div,abs_of_pos (mul_pos hA0 hW0)]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hA hW)

theorem Safe.projected_score_error {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) :
    |b.score a x-b.projectedLogRatio x| ≤ b.projectedScoreError := by
  let z := b.projectedScoreCentralRadius
  have hdMax : 0 ≤ b.dMax := b.dMax_nonneg
  have hz' : z < 1 := hz
  have hgap : 0 ≤ b.kMax-b.k 1 := (abs_nonneg _).trans (b.kp_gap ha)
  have hz0 : 0 ≤ z := div_nonneg (mul_nonneg b.k_nonneg b.tp.le) (by norm_num)
  have hzp : 0 < 1-z^2 := sub_pos.mpr
    ((sq_lt_one_iff_abs_lt_one z).mpr (by rwa [abs_of_nonneg hz0]))
  have he0 : 0 ≤ b.projectedScoreError := by
    unfold projectedScoreError
    change 0 ≤ b.dMax+(b.kMax-b.k 1)*b.t/4+z*(b.dMax+z)+z^3/(1-z^2)
    exact add_nonneg (add_nonneg (add_nonneg hdMax
      (div_nonneg (mul_nonneg hgap b.tp.le) (by norm_num))) (mul_nonneg hz0 (add_nonneg hdMax hz0)))
        (div_nonneg (pow_nonneg hz0 _) hzp.le)
  by_cases hxt : b.t ≤ |x|
  · rw [hs.projected_score_tail ha hxt,sub_self,abs_zero]
    exact he0
  have hx : |x| ≤ b.t := (lt_of_not_ge hxt).le
  let q := b.tent x
  let A := 1+b.d 1*q
  let N := b.k 1*x*q
  let W := b.weight a x
  let r := N/A
  have hq0 := b.tent_ge x
  have hq1 := b.tent_le x
  have hd0 : 0 ≤ b.d 1 := by
    have h := hs.floor 1 (by norm_num) 0 (by simpa using b.tp.le)
    rw [b.weight_inside 1 (by simpa using b.tp.le)] at h
    simpa [tent] using h
  have hA : 1 ≤ A := (le_add_of_nonneg_right (mul_nonneg hd0 hq0))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hW : 1 ≤ W := hs.floor a ha x hx
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hN : |N| ≤ z := by
    unfold N
    rw [abs_mul,abs_mul,abs_of_nonneg b.k_nonneg,abs_of_nonneg hq0]
    unfold z projectedScoreCentralRadius
    rw [mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (b.tent_width x) b.k_nonneg
  have hr : |r| ≤ z := by
    unfold r
    rw [abs_div,abs_of_pos hA0]
    exact (div_le_self (abs_nonneg _) hA).trans hN
  have hr' : r ∈ Icc (-1:ℝ) 1 := abs_le.mp (hr.trans hz.le)
  have hplus : 0 < A+N := by linarith only [(abs_le.mp hN).1,hA,hz']
  have hminus : 0 < A-N := by linarith only [(abs_le.mp hN).2,hA,hz']
  have hp : b.weight 1 x = A-N := by
    rw [b.weight_inside 1 hx]
    dsimp [A,N,q]
    ring
  have hn : b.weight (-1) x = A+N := by
    rw [b.weight_inside (-1) hx,b.d_neg,b.k_neg]
    dsimp [A,N,q]
    ring
  have hell : b.projectedLogRatio x = -artanh r := by
    have hratio : b.pdf 1 x / b.pdf (-1) x = (A-N)/(A+N) := by
      rw [pdf,pdf,rel,rel,hp,hn]
      field_simp [b.cp.ne', hplus.ne', (phi_pos x).ne']
    have hrr : (1+r)/(1-r) = (A+N)/(A-N) := by
      unfold r
      field_simp [hA0.ne', hminus.ne']
    rw [projectedLogRatio,hratio,artanh_eq_half_log hr',hrr,
      log_div hminus.ne' hplus.ne',log_div hplus.ne' hminus.ne']
    ring
  have hshift : |W-A| ≤ b.dMax+z := by
    have hqD : |(b.d a-b.d 1)*q| ≤ b.dMax := by
      have hdd := b.d_bounds ha
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hdd.1),abs_of_nonneg hq0]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hdd.1) hq1).trans (by linarith only [hdd.2])
    have hqK : |(b.k a*x)*q| ≤ z := by
      rw [abs_mul,abs_mul,abs_of_nonneg hq0,mul_assoc]
      unfold z projectedScoreCentralRadius
      rw [mul_div_assoc]
      exact mul_le_mul (b.k_bound ha) (b.tent_width x) (mul_nonneg (abs_nonneg _) hq0) b.k_nonneg
    have hdiff : W-A = (b.d a-b.d 1)*q - (b.k a*x)*q := by
      unfold W
      rw [b.weight_inside a hx]
      dsimp [A,q]
      ring
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add hqD hqK)
  have hnum : |(b.dp a-(b.kp a-b.k 1)*x)*q| ≤ b.dMax+(b.kMax-b.k 1)*b.t/4 := by
    rw [abs_mul,abs_of_nonneg hq0]
    have h₁ := mul_le_mul_of_nonneg_right (abs_sub (b.dp a) ((b.kp a-b.k 1)*x)) hq0
    rw [add_mul,abs_mul,mul_assoc |b.kp a-b.k 1|] at h₁
    have h₂ := mul_le_mul (b.dp_bound ha) hq1 hq0 b.dMax_nonneg
    have h₃ := mul_le_mul (b.kp_gap ha) (b.tent_width x) (mul_nonneg (abs_nonneg _) hq0) hgap
    rw [← mul_div_assoc] at h₃
    simpa only [mul_one] using h₁.trans (add_le_add h₂ h₃)
  have hdecomp : b.score a x + r =
      ((b.dp a-(b.kp a-b.k 1)*x)*q)/W + N*(1/A-1/W) := by
    change b.change a x / W + r = _
    rw [b.change_inside a hx]
    unfold r N
    field_simp [hA0.ne',hW0.ne']
    ring
  have hlin : |b.score a x + r| ≤ b.dMax+(b.kMax-b.k 1)*b.t/4+z*(b.dMax+z) := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_of_pos hW0]
      exact (div_le_self (abs_nonneg _) hW).trans hnum
    · rw [abs_mul]
      exact mul_le_mul hN ((projected_inverse_difference hA hW).trans hshift) (abs_nonneg _) hz0
  rw [hell,sub_neg_eq_add,show b.score a x+artanh r = (b.score a x+r)+(artanh r-r) by ring]
  exact (abs_add_le _ _).trans (add_le_add hlin (projected_artanh_error hr hz))

end TailBridge

end
end V8.RealModel
