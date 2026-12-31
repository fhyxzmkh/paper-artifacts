import V8Math.RoundDepth
import Mathlib.Analysis.Complex.ExponentialBounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B : ℝ} {j l : ℕ}

def roundLevel (l : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => depthAt (l-j) B

theorem depthAt_two (hB : 2 ≤ B) : depthAt 1 B = Real.log (B^2) := by
  simp only [depthAt]
  rw [max_eq_right]
  exact (Real.le_log_iff_exp_le (by nlinarith : 0 < B^2)).mpr
    (by nlinarith [Real.exp_one_lt_d9])

theorem depthAt_small (hB : 2 ≤ B) (hj : 1 ≤ j) :
    depthAt j B ≤ 2*B ∧ depthAt j B / B^2 ≤ 1/2 := by
  have hb : 0 < B := by linarith
  have hd : depthAt j B ≤ Real.log (B^2) :=
    (depthAt_anti (show 1 ≤ B by linarith) hj).trans_eq (depthAt_two hB)
  constructor
  · rw [Real.log_pow] at hd
    norm_num at hd
    linarith [Real.log_le_sub_one_of_pos hb]
  · rw [div_le_iff₀ (by positivity)]
    have hh := Real.log_le_sub_one_of_pos (show 0 < B^2/2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at hh
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem roundLevel_one (hB : 2 ≤ B) (l j : ℕ) : 1 ≤ roundLevel l B (j+1) :=
  depthAt_one _ (by linarith)

theorem roundLevel_mono (hB : 2 ≤ B) (l : ℕ) : Monotone (roundLevel l B) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero => exact zero_le_one.trans (roundLevel_one hB _ _)
  | succ j =>
    rw [roundLevel,roundLevel]
    exact depthAt_anti (by linarith) (by omega)

theorem roundLevel_small (hB : 2 ≤ B) (hj : j < l) :
    roundLevel l B (j+1) ≤ 32*B ∧ roundLevel l B (j+1)/B^2 ≤ 1/2 := by
  obtain ⟨hh,hk⟩ := depthAt_small (j := l-j) hB (by omega)
  rw [roundLevel]
  exact ⟨by linarith,hk⟩

theorem roundLevel_last (hB : 2 ≤ B) (hl : 0 < l) :
    roundLevel l B l = Real.log (B^2) := by
  cases l with
  | zero => omega
  | succ l => rw [roundLevel,show l+1-l=1 by omega,depthAt_two hB]

theorem roundLevel_ratio (hB : 2 ≤ B) (hj : j < l) :
    Real.exp (roundLevel l B j/4)/roundLevel l B (j+1) ≤ 2/depthAt l B := by
  have hb : 1 ≤ B := by linarith
  have hd := zero_lt_one.trans_le (depthAt_one l hb)
  cases j with
  | zero =>
    simp only [roundLevel,Nat.sub_zero,zero_div,Real.exp_zero]
    exact div_le_div_of_nonneg_right (by norm_num) hd.le
  | succ j =>
    let p := roundLevel l B (j+1)
    let q := roundLevel l B (j+1+1)
    have hp : 1 ≤ p := roundLevel_one hB _ _
    have hq : 1 ≤ q := roundLevel_one hB _ _
    have ha : depthAt l B ≤ p := depthAt_anti hb (Nat.sub_le l j)
    have he : p = max 1 (Real.log q) := by
      unfold p q
      rw [roundLevel,roundLevel,show l-j=l-(j+1)+1 by omega,depthAt]
    change Real.exp (p/4)/q ≤ 2/depthAt l B
    have hq0 : 0 < q := by linarith
    rw [div_le_div_iff₀ hq0 hd]
    by_cases h : p ≤ 1
    · have hh : Real.exp (p/4) ≤ 2 := by
        refine (Real.exp_le_exp.mpr (by linarith : p/4 ≤ 1/4)).trans ?_
        exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
      exact mul_le_mul hh (by linarith) hd.le (by norm_num)
    · have hl : p = Real.log q := he.trans (max_eq_right (by
        by_contra! h'
        rw [max_eq_left h'.le] at he
        exact h he.le))
      have heq : q = Real.exp (p/4)*Real.exp (3*p/4) := by
        rw [← Real.exp_add,show p/4+3*p/4=p by ring,hl,Real.exp_log hq0]
      rw [heq,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (3*p/4)])
        (Real.exp_pos _).le

theorem roundLevel_terminal (hB : 2 ≤ B) (hl : 0 < l) :
    Real.exp (roundLevel l B l/4) = √B ∧ √B ≤ 2*roundWeight l B := by
  have hb : 0 < B := by linarith
  have hd := zero_lt_one.trans_le (depthAt_one l (show 1 ≤ B by linarith))
  constructor
  · rw [roundLevel_last hB hl,Real.log_pow]
    norm_num
    rw [show 2*Real.log B/4=Real.log B/2 by ring,Real.exp_half,Real.exp_log hb]
  · have hs : √B ≤ B := by
      apply le_of_sq_le_sq _ hb.le
      rw [Real.sq_sqrt hb.le]
      nlinarith
    rw [roundWeight,← mul_div_assoc,le_div_iff₀ hd]
    nlinarith [mul_le_mul hs (depthAt_small hB hl).1 hd.le hb.le]

end
end V8.RealModel
