import Residual
namespace NNM

-- δ = u², t = f/h. All quantities are scalar here.
theorem sqrt_choice (u t : ℝ) (hu : 0 < u) (h : u < 1) (ht : u^2 ≤ t) :
    u^2 < u ∧ (1-u^2)/(u-u^2) = 1+1/u ∧
    (u + 4*(1-u)*Real.sqrt t)^2 ≤ 25*t := by
  have d : 0 < u - u^2 := by nlinarith
  have p : 0 ≤ t := (sq_nonneg _).trans ht
  have a : u ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt p,Real.sqrt_nonneg t]
  refine ⟨by linarith, ?_, ?_⟩
  · field_simp; ring
  · have b : 0 ≤ 1-u := by linarith
    have c : u + 4*(1-u)*Real.sqrt t ≤ 5*Real.sqrt t := by
      nlinarith [Real.sqrt_nonneg t]
    nlinarith only [pow_le_pow_left₀ (by positivity) c 2,Real.sq_sqrt p]

theorem adaptive (δ t lam D V : ℝ) (p : 0 < δ) (q : 3*δ ≤ 1)
    (r : (1-δ)*t = δ) (nn : 0 ≤ t) (var : V ≤ 2)
    (project : lam^2/18 ≤ D) (spread : D ≤ 25*t*V) :
    |lam| ≤ 37*Real.sqrt δ := by
  have c : 2*t ≤ 3*δ := by nlinarith [mul_nonneg nn (sub_nonneg.mpr q)]
  have d : lam^2 ≤ 1350*δ := by nlinarith
  nlinarith [sq_abs lam,Real.sq_sqrt p.le,Real.sqrt_nonneg δ,abs_nonneg lam]

theorem fixed (n h f s δ : ℝ) (nh : h+f=n) (budget : 3*f ≤ n)
    (n4 : 4 ≤ n) (fp : 0 < f) (defδ : n*δ=f) (sp : 0 ≤ s)
    (test : 1+(h-1)*s^2 ≤ 25*f) :
    |s-δ| ≤ 15*Real.sqrt δ*(1-δ) := by
  have np : 0 < n := by linarith
  have dp : 0 < δ := pos_of_mul_pos_right (by linarith : 0 < n*δ) np.le
  have q : 3*δ ≤ 1 := by apply le_of_mul_le_mul_left _ np; linarith
  have c : s^2 ≤ 100*δ := by
    apply le_of_mul_le_mul_left _ np
    nlinarith only [test,defδ,mul_nonneg (show 0 ≤ 4*(h-1)-n by linarith) (sq_nonneg s)]
  have b : s ≤ 10*Real.sqrt δ := by nlinarith [Real.sq_sqrt dp.le,Real.sqrt_nonneg δ]
  have e : δ ≤ Real.sqrt δ := by nlinarith [Real.sq_sqrt dp.le,Real.sqrt_nonneg δ]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (sub_nonneg.mpr q)]
end NNM
