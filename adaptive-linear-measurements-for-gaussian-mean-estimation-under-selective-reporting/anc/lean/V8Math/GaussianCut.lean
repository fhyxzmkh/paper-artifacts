import V8Math.GaussianPolynomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem polyError_pos : 0 < polyError := by unfold polyError;positivity

theorem phiCut_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 4.25) :
    |phi x-stdPeak*expCut 61 (-x^2/2)| ≤ polyError/5 := by
  have hs : |-(x^2)/2| ≤ (9.1:ℝ) := by
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [hx.1,hx.2]
  have he := expCut_error 61 (-x^2/2) (by norm_num;linarith)
  have hp : 0 < stdPeak := by linarith [peak_interval.1]
  have hu : stdPeak ≤ 1 := by linarith [peak_interval.2]
  rw [phi_eq,← show stdPeak = (√(2*π))⁻¹ from rfl,← mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (he.trans ?_)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hs 61) (by positivity)) (by norm_num : (0:ℝ)≤2)).trans ?_
  norm_num [polyError,Nat.factorial]

theorem QCut_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 4.25) :
    |Q x-(1/2-stdPeak*tailCut 61 x)| ≤ polyError := by
  let f := fun y => Q y-(1/2-stdPeak*tailCut 61 y)
  let d := fun y => -(phi y-stdPeak*expCut 61 (-y^2/2))
  have hd (y : ℝ) : HasDerivAt f (d y) y := by
    have hi := (dQ y).sub (((tailCut_deriv 61 y).const_mul stdPeak).const_sub (1/2))
    convert hi using 1
    unfold d;ring
  have hu (y : ℝ) (hy : y ∈ Icc (0:ℝ) 4.25) : ‖d y‖ ≤ polyError/5 := by
    rw [Real.norm_eq_abs,show d y = -(phi y-stdPeak*expCut 61 (-y^2/2)) from rfl,abs_neg]
    exact phiCut_error hy
  have hz : Q 0 = 1/2 := by
    have he := standardG_tail_symmetry 0
    rw [neg_zero] at he
    linarith
  have he : f 0 = 0 := by simp [f,tailCut,hz]
  have hh := (convex_Icc (0:ℝ) 4.25).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hu (show (0:ℝ) ∈ Icc (0:ℝ) 4.25 by constructor <;> norm_num) hx
  rw [he,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at hh
  have hb : polyError/5*x ≤ polyError := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<5)]
    exact mul_le_mul_of_nonneg_left (hx.2.trans (by norm_num)) polyError_pos.le
  exact hh.trans hb


def expRat (x : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, x^k/(k.factorial:ℚ)
def tailRat (x : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n,
  x*((-x^2/2)^k/(k.factorial:ℚ))/(2*k+1:ℚ)

theorem expRat_cast (x : ℚ) (n : ℕ) : (expRat x n:ℝ) = expCut n x := by
  simp only [expRat,expCut,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]

theorem tailRat_cast (x : ℚ) (n : ℕ) : (tailRat x n:ℝ) = tailCut n x := by
  simp only [tailRat,tailCut,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_neg,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]

end
end V8.RealModel
