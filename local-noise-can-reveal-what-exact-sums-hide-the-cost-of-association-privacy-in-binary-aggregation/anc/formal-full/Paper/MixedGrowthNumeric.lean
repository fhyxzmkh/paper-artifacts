import Paper.MixedFinite

set_option autoImplicit false

namespace Paper

open scoped BigOperators

noncomputable def mixedGrowthFactor (R : ℝ) : ℝ :=
  8*Real.exp (1/2)*Real.sqrt 65*(1+2*R)

theorem mixedGrowth_numeric {h j : ℕ} (hh : 2 ≤ h) (hj : 0 < j) (hjh : j ≤ h)
    {R e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) :
    ((j : ℝ)^j/(j.factorial : ℝ)) * affineReplacementConstant j R e *
        (2*Real.exp (1/2)*Real.sqrt ((64*h+1 : ℕ) : ℝ))^j ≤
      mixedGrowthFactor R^h * (h : ℝ)^(4*h) * e := by
  let G := 1+2*R
  let P := 2*Real.exp (1/2)
  let A := mixedGrowthFactor R
  let b := Real.sqrt (h : ℝ)
  let k := Real.sqrt ((64*h+1 : ℕ) : ℝ)
  have hh₂ : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hjh' : (j : ℝ) ≤ h := by exact_mod_cast hjh
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hb₁ : 1 ≤ b := by unfold b; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hb₀ : 0 ≤ b := by linarith
  have hG : 1 ≤ G := by unfold G; linarith
  have hP : 1 ≤ P := by
    unfold P
    linarith [Real.one_le_exp_iff.2 (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hA : 1 ≤ A := by
    unfold A mixedGrowthFactor
    have ht : (1 : ℝ) ≤ Real.sqrt 65 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.2 (by norm_num))) ht) hG
  have hk : k ≤ Real.sqrt 65 * b := by
    unfold k b
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hbase : 2*((j : ℝ)+1)*G*(P*k) ≤ A*(h : ℝ)*b := by
    calc
      _ ≤ 2*(2*(h : ℝ))*G*(P*(Real.sqrt 65*b)) := by
        gcongr
        linarith
      _ = _ := by unfold A mixedGrowthFactor P G; ring
  have hbase₁ : 1 ≤ A*(h : ℝ)*b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA (by linarith)) hb₁
  have hbase₀ : 0 ≤ 2*((j : ℝ)+1)*G*(P*k) := by
    have hG₀ := zero_le_one.trans hG
    have hP₀ := zero_le_one.trans hP
    unfold k
    positivity
  have hjpow : (j : ℝ)^j ≤ (h : ℝ)^h :=
    (pow_le_pow_left₀ hj₀.le hjh' j).trans (pow_le_pow_right₀ (by linarith) hjh)
  have hbpow : (h : ℝ) ≤ b^h := by
    have hp : b^2 ≤ b^h := pow_le_pow_right₀ hb₁ hh
    unfold b at hp
    rwa [Real.sq_sqrt (by linarith)] at hp
  have hbpower : (j : ℝ)*b^h ≤ (h : ℝ)^h := by
    calc
      _ ≤ b^h*b^h := mul_le_mul_of_nonneg_right (hjh'.trans hbpow) (pow_nonneg hb₀ _)
      _ = _ := by rw [← mul_pow, ← sq, show b^2 = h from Real.sq_sqrt (by linarith)]
  have hEq :
      ((j : ℝ)^j/(j.factorial : ℝ)) * affineReplacementConstant j R e * (P*k)^j =
        (j : ℝ)^j*(j : ℝ)^j * ((j : ℝ)*(2*((j : ℝ)+1)*G*(P*k))^j)*e := by
    unfold affineReplacementConstant G
    simp only [mul_pow]
    field_simp
  change ((j : ℝ)^j/(j.factorial : ℝ)) * affineReplacementConstant j R e * (P*k)^j ≤ _
  rw [hEq]
  calc
    _ ≤ (h : ℝ)^h*(h : ℝ)^h * ((j : ℝ)*(A*(h : ℝ)*b)^h) * e := by
      apply mul_le_mul_of_nonneg_right _ he
      gcongr
      exact (pow_le_pow_left₀ hbase₀ hbase j).trans (pow_le_pow_right₀ hbase₁ hjh)
    _ = A^h*((h : ℝ)^h*(h : ℝ)^h*(h : ℝ)^h)*((j : ℝ)*b^h)*e := by
      simp only [mul_pow]
      ring
    _ ≤ A^h*((h : ℝ)^h*(h : ℝ)^h*(h : ℝ)^h)*(h : ℝ)^h*e := by
      have hA₀ := zero_le_one.trans hA
      gcongr
    _ = _ := by
      change A^h*((h : ℝ)^h*(h : ℝ)^h*(h : ℝ)^h)*(h : ℝ)^h*e =
        A^h*(h : ℝ)^(4*h)*e
      rw [show (4*h : ℕ) = h+h+h+h by omega, pow_add, pow_add, pow_add]
      ring

end Paper

