import Paper.CubeTail
import Paper.LayerMoments
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Hermite.Basic

set_option autoImplicit false

open Filter Polynomial Topology

namespace Paper

variable {T : ℕ}

noncomputable def walshLevelSum (j : ℕ) (y : Row T) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, walshChar I y

private noncomputable def walshGenerating (y : Row T) : ℝ[X] :=
  ∏ t : Fin T, (C (sign (y t)) * X + 1)

private theorem walshGenerating_coeff (y : Row T) (j : ℕ) :
    (walshGenerating y).coeff j = walshLevelSum j y := by
  simpa [walshGenerating, walshLevelSum, layerPolynomial_eq_product, add_comm] using
    layerPolynomial_coeff_eq_walshSum y j

private theorem walshGenerating_derivative (y : Row T) :
    (1 - X ^ 2) * (walshGenerating y).derivative =
      (C (∑ t, sign (y t)) - C (T : ℝ) * X) * walshGenerating y := by
  classical
  let f := fun t : Fin T => C (sign (y t)) * X + 1
  let F := walshGenerating y
  have hF : F = ∏ t, f t := rfl
  have hD : ∀ t, (f t).derivative = C (sign (y t)) := by
    intro t
    simp [f, derivative_mul]
  have hErase (t : Fin T) : (∏ u ∈ Finset.univ.erase t, f u) * f t = F := by
    rw [hF]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ t)
  have hIdentity (t : Fin T) :
      (1 - X ^ 2) * C (sign (y t)) = (C (sign (y t)) - X) * f t := by
    cases ht : y t <;> simp [f, ht, sign] <;> ring
  have hSum : (∑ t : Fin T, (C (sign (y t)) - X)) = C (∑ t, sign (y t)) - C (T : ℝ) * X := by
    simp only [Finset.sum_sub_distrib, map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul, map_natCast]
  change (1 - X ^ 2) * F.derivative = _
  calc
    _ = ∑ t : Fin T, (1 - X ^ 2) * ((∏ u ∈ Finset.univ.erase t, f u) * C (sign (y t))) := by
      rw [hF, derivative_prod_finset, Finset.mul_sum]
      simp only [hD]
    _ = ∑ t : Fin T, (C (sign (y t)) - X) * F := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_left_comm (∏ u ∈ Finset.univ.erase t, f u), hIdentity, ← mul_assoc]
      rw [mul_comm (∏ u ∈ Finset.univ.erase t, f u), mul_assoc, hErase]
    _ = _ := by rw [← Finset.sum_mul, hSum]

theorem walshLevelSum_zero (y : Row T) : walshLevelSum 0 y = 1 := by
  rw [← walshGenerating_coeff]
  change constantCoeff (walshGenerating y) = 1
  simp [walshGenerating]

theorem walshLevelSum_one (y : Row T) : walshLevelSum 1 y = ∑ t, sign (y t) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff 0) (walshGenerating_derivative y)
  have hZero : (walshGenerating y).coeff 0 = 1 := by rw [walshGenerating_coeff, walshLevelSum_zero]
  simp [sub_mul, pow_two, mul_assoc, coeff_derivative, hZero,
    walshGenerating_coeff] at h
  exact h

theorem walshLevelSum_recurrence (j : ℕ) (y : Row T) :
    ((j + 2 : ℕ) : ℝ) * walshLevelSum (j + 2) y =
      (∑ t, sign (y t)) * walshLevelSum (j + 1) y - ((T : ℝ) - (j : ℝ)) * walshLevelSum j y := by
  let F := walshGenerating y
  have hSquare : (X ^ 2 * F.derivative).coeff (j + 1) = (j : ℝ) * F.coeff j := by
    cases j with
    | zero => simp [pow_two, mul_assoc, coeff_X_mul]
    | succ j => simp [pow_two, mul_assoc, coeff_X_mul, coeff_derivative, mul_comm]
  have h := congrArg (fun p : ℝ[X] => p.coeff (j + 1)) (walshGenerating_derivative y)
  change ((1 - X^2) * F.derivative).coeff (j + 1) =
    ((C (∑ t, sign (y t)) - C (T : ℝ) * X) * F).coeff (j + 1) at h
  simp only [sub_mul, coeff_sub, one_mul, hSquare, coeff_derivative, mul_assoc, coeff_C_mul,
    coeff_X_mul] at h
  simp only [← walshGenerating_coeff]
  change ((j + 2 : ℕ) : ℝ) * F.coeff (j + 2) =
    (∑ t, sign (y t)) * F.coeff (j + 1) - ((T : ℝ) - (j : ℝ)) * F.coeff j
  push_cast at h ⊢
  nlinarith only [h]

noncomputable def normalizedWalshLevel (j : ℕ) (y : Row T) : ℝ :=
  Real.sqrt (T : ℝ)^j * walshLevelSum j y / (T.choose j : ℝ)

theorem normalizedWalshLevel_zero (y : Row T) : normalizedWalshLevel 0 y = 1 := by
  simp [normalizedWalshLevel, walshLevelSum_zero]

theorem normalizedWalshLevel_one (hT : 0 < T) (y : Row T) :
    normalizedWalshLevel 1 y = normalizedSignSum y := by
  have hS := Real.sqrt_pos.2 (show 0 < (T : ℝ) by exact_mod_cast hT)
  have hs := Real.sq_sqrt (Nat.cast_nonneg T : 0 ≤ (T : ℝ))
  simp only [normalizedWalshLevel, walshLevelSum_one, Nat.choose_one_right, pow_one, normalizedSignSum]
  field_simp
  rw [hs, mul_comm]

theorem normalizedWalshLevel_recurrence (j : ℕ) (hj : j + 2 ≤ T) (y : Row T) :
    normalizedWalshLevel (j + 2) y =
      (normalizedSignSum y * normalizedWalshLevel (j + 1) y -
        ((j + 1 : ℕ) : ℝ) * normalizedWalshLevel j y) /
      (1 - ((j + 1 : ℕ) : ℝ) / (T : ℝ)) := by
  let s := Real.sqrt (T : ℝ)
  let A := fun k => walshLevelSum k y
  let S := ∑ t, sign (y t)
  let C := fun k => (T.choose k : ℝ)
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hs : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s^2 = (T : ℝ) := Real.sq_sqrt hT.le
  have hc₀ : C j ≠ 0 := by
    unfold C
    exact_mod_cast (Nat.choose_pos (show j ≤ T by omega)).ne'
  have hc₁ : C (j + 1) ≠ 0 := by
    unfold C
    exact_mod_cast (Nat.choose_pos (show j+1 ≤ T by omega)).ne'
  have hc₂ : C (j + 2) ≠ 0 := by
    unfold C
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hb : (1 - ((j + 1 : ℕ) : ℝ) / (T : ℝ)) ≠ 0 := by
    have hlt : ((j + 1 : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast (show j+1 < T by omega)
    exact (sub_pos.2 ((div_lt_one₀ hT).2 hlt)).ne'
  have hC₁ : C (j+2) * ((j+2 : ℕ) : ℝ) = C (j+1) * ((T : ℝ) - ((j+1 : ℕ) : ℝ)) := by
    unfold C
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq T (j+1))
    simpa only [Nat.cast_mul, Nat.cast_sub (show j+1 ≤ T by omega)] using h
  have hC₀ : C (j+1) * ((j+1 : ℕ) : ℝ) = C j * ((T : ℝ) - (j : ℝ)) := by
    unfold C
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq T j)
    simpa only [Nat.cast_mul, Nat.cast_sub (show j ≤ T by omega)] using h
  have hRatio₁ : (1 - ((j + 1 : ℕ) : ℝ)/(T : ℝ)) / C (j+2) =
      ((j+2 : ℕ) : ℝ) / (T : ℝ) / C (j+1) := by
    rw [one_sub_div hT.ne', div_right_comm _ (T : ℝ), div_right_comm ((j+2 : ℕ) : ℝ) (T : ℝ)]
    congr 1
    apply (div_eq_div_iff hc₂ hc₁).2
    nlinarith only [hC₁]
  have hRatio₀ : ((T : ℝ) - (j : ℝ)) / C (j+1) = ((j+1 : ℕ) : ℝ) / C j := by
    apply (div_eq_div_iff hc₁ hc₀).2
    nlinarith only [hC₀]
  have hsPow : s^(j+2)/(T : ℝ) = s^j := by
    rw [pow_add, hs2, mul_div_cancel_right₀ _ hT.ne']
  have hRaw : ((j + 2 : ℕ) : ℝ) * A (j + 2) =
      S * A (j + 1) - ((T : ℝ) - (j : ℝ)) * A j := walshLevelSum_recurrence j y
  apply (eq_div_iff hb).2
  change s^(j+2) * A (j+2) / C (j+2) * (1 - ((j+1 : ℕ) : ℝ)/(T : ℝ)) =
    S/s * (s^(j+1) * A (j+1) / C (j+1)) - ((j+1 : ℕ) : ℝ) * (s^j * A j / C j)
  calc
    _ = ((1 - ((j+1 : ℕ) : ℝ)/(T : ℝ)) / C (j+2)) * (s^(j+2) * A (j+2)) := by ring
    _ = (s^(j+2)/(T : ℝ) / C (j+1)) * (((j+2 : ℕ) : ℝ) * A (j+2)) := by rw [hRatio₁]; ring
    _ = (s^j / C (j+1)) * (S * A (j+1) - ((T : ℝ) - (j : ℝ)) * A j) := by rw [hsPow, hRaw]
    _ = _ := by
      rw [mul_sub]
      congr 1
      · have hs' : s^(j+1)/s = s^j := by rw [pow_succ, mul_div_cancel_right₀ _ hs.ne']
        calc
          _ = (S * A (j+1) / C (j+1)) * s^j := by ring
          _ = _ := by rw [← hs']; ring
      · calc
          _ = (((T : ℝ) - (j : ℝ))/C (j+1)) * (s^j * A j) := by ring
          _ = _ := by rw [hRatio₀]; ring

noncomputable def normalizedWalshPolynomial (T : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | j + 2 =>
      C ((1 - ((j + 1 : ℕ) : ℝ) / (T : ℝ))⁻¹) *
        (X * normalizedWalshPolynomial T (j + 1) -
          C ((j + 1 : ℕ) : ℝ) * normalizedWalshPolynomial T j)

theorem normalizedWalshPolynomial_eval (hT : 0 < T) (y : Row T) (j : ℕ) (hj : j ≤ T) :
    (normalizedWalshPolynomial T j).eval (normalizedSignSum y) = normalizedWalshLevel j y := by
  induction j using Nat.twoStepInduction with
  | zero => simp [normalizedWalshPolynomial, normalizedWalshLevel_zero]
  | one => simp [normalizedWalshPolynomial, normalizedWalshLevel_one hT]
  | more j h₀ h₁ =>
      rw [normalizedWalshPolynomial, normalizedWalshLevel_recurrence j hj]
      simp only [eval_mul, eval_C, eval_sub, eval_X, h₁ (by omega : j+1 ≤ T), h₀ (by omega : j ≤ T)]
      simp only [div_eq_inv_mul]

private noncomputable def realHermite (j : ℕ) : ℝ[X] :=
  (Polynomial.hermite j).map (algebraMap ℤ ℝ)

private theorem realHermite_recurrence (j : ℕ) :
    realHermite (j + 2) = X * realHermite (j + 1) - C ((j+1 : ℕ) : ℝ) * realHermite j := by
  unfold realHermite
  rw [Polynomial.hermite_add_two]
  simp [Nat.cast_succ]

theorem normalizedWalshPolynomial_coeff_tendsto (j k : ℕ) :
    Tendsto (fun T : ℕ => (normalizedWalshPolynomial T j).coeff k)
      atTop (𝓝 (((Polynomial.hermite j).map (algebraMap ℤ ℝ)).coeff k)) := by
  change Tendsto (fun T : ℕ => (normalizedWalshPolynomial T j).coeff k) atTop (𝓝 ((realHermite j).coeff k))
  induction j using Nat.twoStepInduction generalizing k with
  | zero => simp [normalizedWalshPolynomial, realHermite, Polynomial.hermite_zero]
  | one => simp [normalizedWalshPolynomial, realHermite]
  | more j h₀ h₁ =>
      have hInv : Tendsto (fun T : ℕ => ((T : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hDen : Tendsto (fun T : ℕ => 1 - ((j + 1 : ℕ) : ℝ)/(T : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hInv.const_mul ((j+1 : ℕ) : ℝ))
      have hScale : Tendsto (fun T : ℕ => (1 - ((j + 1 : ℕ) : ℝ)/(T : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using hDen.inv₀ (by norm_num)
      have hX : Tendsto (fun T => (X * normalizedWalshPolynomial T (j + 1)).coeff k)
          atTop (𝓝 ((X * realHermite (j + 1)).coeff k)) := by
        cases k with
        | zero => simpa only [coeff_X_mul_zero] using tendsto_const_nhds (x := (0 : ℝ))
        | succ k => simpa only [coeff_X_mul] using h₁ k
      simp only [normalizedWalshPolynomial, realHermite_recurrence j, coeff_C_mul, coeff_sub]
      simpa using hScale.mul (hX.sub ((h₀ k).const_mul ((j+1 : ℕ) : ℝ)))

end Paper
