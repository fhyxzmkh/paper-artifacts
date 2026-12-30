import Paper.GaussianNumericEnclosures
import Paper.GaussianMomentTarget
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

namespace Paper

open Set

def gaussianCertEpsilon : Fin 4 → ℚ := ![1,2,4,8]
def gaussianCertRadius : ℚ := 1/1000000000
def gaussianFirstCenter : Fin 4 → ℚ := ![0.3974630104671865,0.7864802550028305,1.515637659166768,2.7429447906355433]
def gaussianFirstShown : Fin 4 → ℚ := ![0.397463,0.786480,1.515638,2.742945]

def gaussianFirstResidualBall (e x : ℚ) : RationalBall :=
  ((gaussianExpBall e).sub (RationalBall.point 1)).mul
    ((gaussianDensityBall x).sub ((RationalBall.point x).mul (gaussianSurvivalBall x))) |>.sub
      (RationalBall.point x)

theorem gaussianFirstResidualBall_covers {e x : ℚ} (he : |e| ≤ 8) (hx : |x| ≤ 4) :
    (gaussianFirstResidualBall e x).Covers (gaussianFirstResidual (Real.exp (e : ℝ)) (x : ℝ)) := by
  unfold gaussianFirstResidual gaussianFirstResidualBall
  norm_cast
  exact RationalBall.covers_sub (RationalBall.covers_mul
    (RationalBall.covers_sub (gaussianExpBall_covers e he) (RationalBall.covers_point 1))
    (RationalBall.covers_sub (gaussianDensityBall_covers x hx)
      (RationalBall.covers_mul (RationalBall.covers_point x) (gaussianSurvivalBall_covers x hx))))
    (RationalBall.covers_point x)

private theorem gaussianCertEpsilon_pos (i : Fin 4) : 0 < gaussianCertEpsilon i := by
  fin_cases i <;> decide +kernel

private theorem gaussianCertEpsilon_le (i : Fin 4) : |gaussianCertEpsilon i| ≤ 8 := by
  fin_cases i <;> decide +kernel

private theorem gaussianFirstLower_lt_error (i : Fin 4) :
    let b := gaussianFirstResidualBall (gaussianCertEpsilon i) (gaussianFirstCenter i-gaussianCertRadius)
    b.2 < b.1 := by
  fin_cases i <;> decide +kernel

private theorem gaussianFirstUpper_lt_error (i : Fin 4) :
    let b := gaussianFirstResidualBall (gaussianCertEpsilon i) (gaussianFirstCenter i+gaussianCertRadius)
    b.2 < -b.1 := by
  fin_cases i <;> decide +kernel

theorem gaussianMomentValue_first_mem_certified_box (i : Fin 4) :
    gaussianMomentValue (gaussianCertEpsilon i : ℝ) 1 ∈
      Icc ((gaussianFirstCenter i-gaussianCertRadius : ℚ) : ℝ)
        ((gaussianFirstCenter i+gaussianCertRadius : ℚ) : ℝ) := by
  let e := gaussianCertEpsilon i
  let l := gaussianFirstCenter i-gaussianCertRadius
  let u := gaussianFirstCenter i+gaussianCertRadius
  have he : 0 < (e : ℝ) := by exact_mod_cast gaussianCertEpsilon_pos i
  have hl : 0 ≤ l := by fin_cases i <;> decide +kernel
  have hlu : l ≤ u := by fin_cases i <;> decide +kernel
  have hl4 : |l| ≤ 4 := by fin_cases i <;> decide +kernel
  have hu4 : |u| ≤ 4 := by fin_cases i <;> decide +kernel
  have hL := RationalBall.positive (gaussianFirstResidualBall_covers (gaussianCertEpsilon_le i) hl4)
    (gaussianFirstLower_lt_error i)
  have hU := RationalBall.positive
    (RationalBall.covers_neg (gaussianFirstResidualBall_covers (gaussianCertEpsilon_le i) hu4))
    (gaussianFirstUpper_lt_error i)
  rw [gaussianMomentValue_eq_capacity he.le]
  exact gaussianMomentCapacity_one_mem_of_bracket (Real.one_lt_exp_iff.mpr he)
    (by exact_mod_cast hl) (by exact_mod_cast hlu) hL.le (neg_nonneg.mp hU.le)

theorem gaussianMomentValue_first_rounding (i : Fin 4) :
    |gaussianMomentValue (gaussianCertEpsilon i : ℝ) 1-(gaussianFirstShown i : ℝ)| <
      1/2000000 := by
  obtain ⟨hl,hu⟩ := gaussianMomentValue_first_mem_certified_box i
  have h₁ : (gaussianFirstShown i : ℝ)-1/2000000 <
      (gaussianFirstCenter i-gaussianCertRadius : ℚ) := by
    fin_cases i <;> norm_num [gaussianFirstShown,gaussianFirstCenter,gaussianCertRadius]
  have h₂ : ((gaussianFirstCenter i+gaussianCertRadius : ℚ) : ℝ) <
      (gaussianFirstShown i : ℝ)+1/2000000 := by
    fin_cases i <;> norm_num [gaussianFirstShown,gaussianFirstCenter,gaussianCertRadius]
  exact abs_lt.mpr ⟨by linarith only [h₁,hl],by linarith only [h₂,hu]⟩

end Paper

