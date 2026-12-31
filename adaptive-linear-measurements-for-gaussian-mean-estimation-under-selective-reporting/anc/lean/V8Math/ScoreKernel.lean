import V8Math.EvenSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gaussian_quadratic_tilt {q : ℝ} (hq : 0 < q) :
    (∫ x, Real.exp ((1-q)*x^2/2) ∂standardG) = 1/√q := by
  have he (x : ℝ) : phi x * Real.exp ((1-q)*x^2/2) =
      (√(2*π))⁻¹*Real.exp (-(q/2)*x^2) := by
    rw [phi_eq,mul_assoc,← Real.exp_add,show -x^2/2+(1-q)*x^2/2= -(q/2)*x^2 by ring]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ x, phi x * Real.exp ((1-q)*x^2/2)) = _
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian,show π/(q/2) = 2*π/q by ring,Real.sqrt_div (by positivity)]
  field_simp

def scoreKernel (p x : ℝ) := Real.exp (-(x^2)/(2*(1-p)))/√(1-p)
def scoreDrop (p x : ℝ) := 1-scoreKernel p x

variable {p : ℝ}

theorem scoreKernel_cont (p : ℝ) : Continuous (scoreKernel p) := by
  unfold scoreKernel
  fun_prop

theorem scoreDrop_cont (p : ℝ) : Continuous (scoreDrop p) :=
  continuous_const.sub (scoreKernel_cont _)

theorem scoreDrop_even (p x : ℝ) : scoreDrop p (-x) = scoreDrop p x := by
  rw [scoreDrop,scoreDrop,scoreKernel,scoreKernel,neg_sq]

theorem scoreKernel_bound (hp : p ≤ 1/2) (x : ℝ) : 0 ≤ scoreKernel p x ∧ scoreKernel p x ≤ 2 := by
  have h0 : 0 < 1-p := by linarith
  have hs : (1:ℝ)/2 ≤ √(1-p) := Real.le_sqrt_of_sq_le (by linarith)
  have he : Real.exp (-(x^2)/(2*(1-p))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold scoreKernel
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < √(1-p))).mpr (by linarith)⟩

theorem scoreDrop_bound (hp : p ≤ 1/2) (x : ℝ) : |scoreDrop p x| ≤ 1 := by
  obtain ⟨h1,h2⟩ := scoreKernel_bound hp x
  unfold scoreDrop
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scoreKernel_mean (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ y, scoreKernel p (√p*y) ∂standardG) = 1 := by
  obtain ⟨hl,hu⟩ := hp
  have h0 : 0 < 1-p := by linarith
  have he (y : ℝ) : -( (√p*y)^2)/(2*(1-p)) = (1-1/(1-p))*y^2/2 := by
    rw [mul_pow,Real.sq_sqrt hl]
    field_simp
    ring
  simp_rw [scoreKernel,he]
  rw [integral_div,gaussian_quadratic_tilt (by positivity),Real.sqrt_div zero_le_one,Real.sqrt_one]
  field_simp

theorem scoreKernel_second (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ y, scoreKernel p (√p*y)^2 ∂standardG) = 1/√(1-p^2) := by
  obtain ⟨hl,hu⟩ := hp
  have h0 : 0 < 1-p := by linarith
  have he (y : ℝ) : scoreKernel p (√p*y)^2 =
      Real.exp ((1-(1+p)/(1-p))*y^2/2)/(1-p) := by
    rw [scoreKernel,div_pow,Real.sq_sqrt h0.le,sq (Real.exp _),← Real.exp_add,mul_pow,
      Real.sq_sqrt hl]
    congr 2
    field_simp
    ring
  simp_rw [he]
  rw [integral_div,gaussian_quadratic_tilt (by positivity),Real.sqrt_div (by positivity),
    show 1-p^2 = (1+p)*(1-p) by ring,Real.sqrt_mul (by positivity)]
  field_simp
  exact Real.sq_sqrt h0.le

end
end V8.RealModel
