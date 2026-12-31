import V8Math.PathDerivative

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A bounded test whose derivative pays the quadratic term in the score bound. -/
def pathDen (t w : ℝ) := 4+w^2+2*t*w
def pathPay (t w : ℝ) := 8*w/pathDen t w

variable {a t u : ℝ}

theorem path_near_bound (ha : a ∈ pathInterval) (ht : t ∈ pathNear a) : |t| ≤ 1.5 := by
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2,ha.1,ha.2]

theorem path_den (ht : |t| ≤ 1.5) (w : ℝ) : 0 < pathDen t w ∧ |w| ≤ pathDen t w := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  unfold pathDen
  constructor
  · linarith only [hs,sq_nonneg (t+w)]
  have hb : |2*t*w| ≤ 3*|w| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith only [(abs_le.mp hb).1,sq_nonneg (|w|-2),sq_abs w]

theorem path_pay_bound (ht : |t| ≤ 1.5) (w : ℝ) : |pathPay t w| ≤ 8 := by
  obtain ⟨hd,hw⟩ := path_den ht w
  rw [pathPay,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by norm_num : (0:ℝ) < 8),
    div_le_iff₀ hd]
  linarith

theorem path_pay_diff (ht : |t| ≤ 1.5) (hu : |u| ≤ 1.5) (w : ℝ) :
    |pathPay t w-pathPay u w| ≤ 16*|t-u| := by
  have hd := (path_den ht w).1
  have he := (path_den hu w).1
  have h : pathPay t w-pathPay u w = -(pathPay t w*pathPay u w)/4*(t-u) := by
    unfold pathPay
    field_simp
    unfold pathDen
    ring
  rw [h,abs_mul,abs_div,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh := mul_le_mul (path_pay_bound ht w) (path_pay_bound hu w) (abs_nonneg _) (by norm_num)
  linarith only [hh]

theorem path_pay_deriv (ht : |t| ≤ 1.5) (w : ℝ) :
    HasDerivAt (fun y => pathPay y w) (-(pathPay t w)^2/4) t := by
  have hd := (path_den ht w).1
  have hh : HasDerivAt (fun y => pathDen y w) (2*w) t := by
    simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul 2).mul_const w).const_add (4+w^2))
  convert (hasDerivAt_const t (8*w)).div hh hd.ne' using 1
  · rfl
  unfold pathPay
  ring

theorem path_pay_plus (w : ℝ) : 1-(w-1)^2 ≤ pathPay 1 w := by
  rw [pathPay,le_div_iff₀ (path_den (by norm_num : |(1:ℝ)| ≤ 1.5) w).1,pathDen]
  linarith only [sq_nonneg (w^2)]

theorem path_pay_minus (w : ℝ) : pathPay (-1) w ≤ (w+1)^2-1 := by
  rw [pathPay,div_le_iff₀ (path_den (by norm_num : |(-1:ℝ)| ≤ 1.5) w).1,pathDen]
  linarith only [sq_nonneg (w^2)]

end
end V8.RealModel
