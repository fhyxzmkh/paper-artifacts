import V8Math.ProjectedPath
import V8Math.BridgeInformation
import V8Math.FourthLp

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 280000

namespace V8.RealModel.TailBridge
noncomputable section

variable {b : TailBridge} {l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.projected_score_central_bound {a x : ℝ} (ha : |a| ≤ 1) (hx : |x| ≤ b.t) :
    |b.score a x| ≤ (b.dMax+b.kMax*b.t/4)/l := by
  have hkp := b.kp_bounds ha
  have hkn : 0 ≤ b.kp a := b.kMin_nonneg.trans hkp.1
  have hkM : 0 ≤ b.kMax := hkn.trans hkp.2
  have hq := b.tent_ge x
  have hA : |b.dp a-b.kp a*x| ≤ b.dMax+b.kMax*|x| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hkn]
    exact add_le_add (b.dp_bound ha) (mul_le_mul_of_nonneg_right hkp.2 (abs_nonneg _))
  have hB : |b.change a x| ≤ b.dMax+b.kMax*b.t/4 := calc
    _ = |b.dp a-b.kp a*x| * b.tent x := by
      rw [b.change_inside a hx,abs_mul,abs_of_nonneg hq]
    _ ≤ (b.dMax+b.kMax*|x|)*b.tent x := mul_le_mul_of_nonneg_right hA hq
    _ = b.dMax*b.tent x+b.kMax*(|x| * b.tent x) := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add (mul_le_of_le_one_right b.dMax_nonneg (b.tent_le x))
        (mul_le_mul_of_nonneg_left (b.tent_width x) hkM)
  rw [score,abs_div,abs_of_pos (hs.positive ha x)]
  exact (div_le_div_of_nonneg_right hB (hs.positive ha x).le).trans
    (div_le_div_of_nonneg_left
      (add_nonneg b.dMax_nonneg (div_nonneg (mul_nonneg hkM b.tp.le) (by norm_num)))
      hs.pos (hs.floor a ha x hx))

private theorem Safe.projected_score_growth {a : ℝ} (ha : |a| ≤ 1) :
    ∃ C ≥ (0:ℝ), ∀ x, |b.score a x| ≤ C*(|x|+1) := by
  let R := (b.dMax+b.kMax*b.t/4)/l
  let C := max R b.h
  have hC : 0 ≤ C := b.hp.le.trans (le_max_right _ _)
  refine ⟨C,hC,fun x => ?_⟩
  have hle (u : ℝ) (hu : b.t ≤ u) : |b.excess u| ≤ C*(|u|+1) := by
    rw [excess,abs_mul,abs_of_nonneg b.hp.le,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_mul (le_max_right _ _) (by linarith only [le_abs_self u,b.tp])
      (sub_nonneg.mpr hu) hC
  by_cases hx : |x| ≤ b.t
  · exact (hs.projected_score_central_bound ha hx).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hC (by linarith only [abs_nonneg x])))
  rcases le_total 0 x with hx' | hx'
  · rw [hs.score_right ha (by simpa only [abs_of_nonneg hx'] using (lt_of_not_ge hx).le)]
    exact hle x (by simpa only [abs_of_nonneg hx'] using (lt_of_not_ge hx).le)
  · have hu : b.t ≤ -x := by simpa only [abs_of_nonpos hx'] using (lt_of_not_ge hx).le
    have h := hle (-x) hu
    have he := b.score_neg a (-x)
    rw [neg_neg] at he
    have hs' := hs.score_right (a := -a) (by rwa [abs_neg]) hu
    rw [hs'] at he
    rw [he,abs_neg]
    rwa [abs_neg] at h

theorem Safe.projected_score_fourth_lp {a : ℝ} (ha : |a| ≤ 1) :
    FourthLp (b.score a) (b.law a) := by
  refine ⟨hs.score_lp ha,?_⟩
  apply (memLp_two_iff_integrable_sq ((b.score_meas a).pow_const (2:ℕ)).aestronglyMeasurable).mpr
  obtain ⟨C,hC,hb⟩ := hs.projected_score_growth ha
  let _ := hs.prob ha
  have hI : Integrable (fun x => (8*C^4)*(x^4+1)) (b.law a) :=
    ((hs.power_int ha 4).add (integrable_const (1:ℝ))).const_mul _
  have hM : Measurable (fun x => (b.score a x^2)^2) :=
    ((b.score_meas a).pow_const (2:ℕ)).pow_const (2:ℕ)
  refine hI.mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h₁ : (|x|+1)^2 ≤ 2*(x^2+1) := by
    nlinarith only [sq_nonneg (|x|-1),sq_abs x]
  have h₂ : (x^2+1)^2 ≤ 2*(x^4+1) := by nlinarith only [sq_nonneg (x^2-1)]
  have h₃ : (|x|+1)^4 ≤ 8*(x^4+1) := calc
    _ = ((|x|+1)^2)^2 := by ring
    _ ≤ (2*(x^2+1))^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = 4*(x^2+1)^2 := by ring
    _ ≤ _ := by linarith only [h₂]
  calc
    _ = |b.score a x|^4 := by rw [← sq_abs (b.score a x)]; ring
    _ ≤ (C*(|x|+1))^4 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 4
    _ = C^4*(|x|+1)^4 := by rw [mul_pow]
    _ ≤ _ := by
      calc
        _ ≤ C^4*(8*(x^4+1)) := mul_le_mul_of_nonneg_left h₃ (pow_nonneg hC _)
        _ = _ := by ring

end
end V8.RealModel.TailBridge

