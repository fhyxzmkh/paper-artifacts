import V8Math.GaussianBox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Wide

def polyError : ℝ := 2*13^75/(Nat.factorial 75:ℝ)
theorem polyError_small : polyError < 1/10^21 := by norm_num [polyError,Nat.factorial]

theorem polyError_pos : 0 < polyError := by unfold polyError;positivity

theorem phiCut_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    |phi x-stdPeak*expCut 75 (-x^2/2)| ≤ polyError/5 := by
  have hs : |-(x^2)/2| ≤ (12.5:ℝ) := by
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [hx.1,hx.2]
  have he := expCut_error 75 (-x^2/2) (by norm_num;linarith)
  have hp : 0 < stdPeak := by linarith [peak_interval.1]
  have hu : stdPeak ≤ 1 := by linarith [peak_interval.2]
  rw [phi_eq,← show stdPeak = (√(2*π))⁻¹ from rfl,← mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (he.trans ?_)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hs 75) (by positivity)) (by norm_num : (0:ℝ)≤2)).trans ?_
  norm_num [polyError,Nat.factorial]

theorem QCut_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    |Q x-(1/2-stdPeak*tailCut 75 x)| ≤ polyError := by
  let f := fun y => Q y-(1/2-stdPeak*tailCut 75 y)
  let d := fun y => -(phi y-stdPeak*expCut 75 (-y^2/2))
  have hd (y : ℝ) : HasDerivAt f (d y) y := by
    have hi := (dQ y).sub (((tailCut_deriv 75 y).const_mul stdPeak).const_sub (1/2))
    convert hi using 1
    unfold d;ring
  have hu (y : ℝ) (hy : y ∈ Icc (0:ℝ) 5) : ‖d y‖ ≤ polyError/5 := by
    rw [Real.norm_eq_abs,show d y = -(phi y-stdPeak*expCut 75 (-y^2/2)) from rfl,abs_neg]
    exact phiCut_error hy
  have hz : Q 0 = 1/2 := by
    have he := standardG_tail_symmetry 0
    rw [neg_zero] at he
    linarith
  have he : f 0 = 0 := by simp [f,tailCut,hz]
  have hh := (convex_Icc (0:ℝ) 5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hu (show (0:ℝ) ∈ Icc (0:ℝ) 5 by constructor <;> norm_num) hx
  rw [he,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at hh
  have hb : polyError/5*x ≤ polyError := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<5)]
    exact mul_le_mul_of_nonneg_left (hx.2.trans (by norm_num)) polyError_pos.le
  exact hh.trans hb



def gaussianOK (x p q : ℚ) : Bool :=
  let a := expRat (-x^2/2) 75
  let b := tailRat x 75
  let l := (0.39894228040143:ℚ)
  let h := (0.39894228040144:ℚ)
  let δ := (1/10^12:ℚ)
  let e := (1/10^21:ℚ)
  decide (0 ≤ x ∧ x ≤ 5 ∧ 0 ≤ a ∧ 0 ≤ b ∧ p-δ+e ≤ l*a ∧ h*a ≤ p+δ-e ∧
    q-δ+e ≤ 1/2-h*b ∧ 1/2-l*b ≤ q+δ-e)

def GaussianBox (x p q : ℝ) :=
  p-1/10^12 < phi x ∧ phi x < p+1/10^12 ∧ q-1/10^12 < Q x ∧ Q x < q+1/10^12

theorem box_enclose {x p q a b u e : ℝ}
    (h : 0 ≤ a ∧ 0 ≤ b ∧ p-1/10^12+1/10^21 ≤ 0.39894228040143*a ∧
      0.39894228040144*a ≤ p+1/10^12-1/10^21 ∧
      q-1/10^12+1/10^21 ≤ 1/2-0.39894228040144*b ∧
      1/2-0.39894228040143*b ≤ q+1/10^12-1/10^21)
    (hp : |phi x-u*a| ≤ e/5) (hq : |Q x-(1/2-u*b)| ≤ e)
    (hu : 0.39894228040143 < u ∧ u < 0.39894228040144)
    (he : e < 1/10^21) : GaussianBox x p q := by
  obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  have hl := mul_le_mul_of_nonneg_right hu.1.le ha
  have hh := mul_le_mul_of_nonneg_right hu.2.le ha
  have kl := mul_le_mul_of_nonneg_right hu.1.le hb
  have kh := mul_le_mul_of_nonneg_right hu.2.le hb
  unfold GaussianBox
  constructor
  · linarith only [hp₁,he,hl,h₁]
  refine ⟨?_,?_,?_⟩
  · linarith only [hp₂,he,hh,h₂]
  · linarith only [hq₁,he,kh,h₃]
  · linarith only [hq₂,he,kl,h₄]

set_option maxRecDepth 5000 in
theorem gaussianOK_sound (x p q : ℚ) (h : gaussianOK x p q = true) :
    GaussianBox x p q := by
  unfold gaussianOK at h
  dsimp only at h
  obtain ⟨hx,hx',ha,hb,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true h
  have hx₀ := (Rat.cast_le (K := ℝ)).mpr hx
  have hx₁ := (Rat.cast_le (K := ℝ)).mpr hx'
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hp := (Rat.cast_le (K := ℝ)).mpr h₁
  have hp' := (Rat.cast_le (K := ℝ)).mpr h₂
  have hq := (Rat.cast_le (K := ℝ)).mpr h₃
  have hq' := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast [expRat_cast,tailRat_cast] at hx₀ hx₁ ha' hb' hp hp' hq hq'
  have hx'' : (x:ℝ) ∈ Icc (0:ℝ) 5 := ⟨hx₀,hx₁⟩
  exact box_enclose (e := polyError) (u := stdPeak) (a := expCut 75 (-(x:ℝ)^2/2))
    (b := tailCut 75 x) ⟨ha',hb',hp,hp',hq,hq'⟩ (phiCut_error hx'') (QCut_error hx'')
    peak_interval polyError_small


end Wide

end
end V8.RealModel
