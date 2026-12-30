import Paper.Cube

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private theorem sum_weight_maskWith (Q : Channel T) (x : Row T) :
    ∑ u, Q.weight x (maskWith x u) = 1 :=
  (Fintype.sum_equiv (maskEquiv x) _ (Q.weight x) (fun _ => rfl)).trans (Q.mass x)

/-- Distribution of the product of the uniform input row and the reported row. -/
noncomputable def averagedMask (Q : Channel T) : MaskLaw T where
  weight u := uniformMean (fun x => Q.weight x (maskWith x u))
  nonneg u := div_nonneg (Finset.sum_nonneg fun x _ => Q.nonneg x (maskWith x u)) (Nat.cast_nonneg _)
  mass := by
    simp only [uniformMean, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [sum_weight_maskWith]

private theorem maskWith_shift (x v w : Row T) :
    maskWith (maskWith v (maskWith w x)) w = maskWith x v := by
  funext t
  unfold maskWith
  cases x t <;> cases v t <;> cases w t <;> decide

theorem averagedMask_weight_ratio (Q : Channel T) (ε : ℝ) (hp : PureLDP Q ε) (v w : Row T) :
    (averagedMask Q).weight v ≤ Real.exp ε * (averagedMask Q).weight w := by
  let e := (maskEquiv w).trans (maskEquiv v)
  have he (x : Row T) : maskWith (e x) w = maskWith x v := maskWith_shift x v w
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => Q.weight x (maskWith x v))
    (g := fun x => Real.exp ε * Q.weight (e x) (maskWith (e x) w))
    (fun x _ => by rw [he]; exact hp x (e x) _)
  have hchange := Fintype.sum_equiv e (fun x => Q.weight (e x) (maskWith (e x) w))
    (fun x => Q.weight x (maskWith x w)) (fun _ => rfl)
  rw [← Finset.mul_sum, hchange] at hs
  change (∑ x, Q.weight x (maskWith x v)) / (Fintype.card (Row T) : ℝ) ≤
    Real.exp ε * ((∑ x, Q.weight x (maskWith x w)) / (Fintype.card (Row T) : ℝ))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

noncomputable def MaskLaw.density (q : MaskLaw T) (v : Row T) : ℝ :=
  (Fintype.card (Row T) : ℝ) * q.weight v

theorem MaskLaw.uniformMean_density (q : MaskLaw T) : uniformMean q.density = 1 := by
  simp only [uniformMean, MaskLaw.density, ← Finset.mul_sum, q.mass, mul_one]
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  exact div_self hcard

theorem averagedMask_density_bounds (Q : Channel T) (ε : ℝ) (hp : PureLDP Q ε) (v : Row T) :
    1 / Real.exp ε ≤ (averagedMask Q).density v ∧ (averagedMask Q).density v ≤ Real.exp ε := by
  let q := averagedMask Q
  have hupper := Finset.sum_le_sum (s := Finset.univ) (fun w _ => averagedMask_weight_ratio Q ε hp v w)
  have hlower := Finset.sum_le_sum (s := Finset.univ) (fun w _ => averagedMask_weight_ratio Q ε hp w v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    (averagedMask Q).mass, mul_one] at hupper hlower
  refine ⟨(div_le_iff₀ (Real.exp_pos ε)).2 ?_, hupper⟩
  change 1 ≤ (Fintype.card (Row T) : ℝ) * (Real.exp ε * q.weight v) at hlower
  change 1 ≤ (Fintype.card (Row T) : ℝ) * q.weight v * Real.exp ε
  convert hlower using 1
  ring

theorem averagedMask_density_sq (Q : Channel T) (ε : ℝ) (hp : PureLDP Q ε) :
    uniformMean (fun v => ((averagedMask Q).density v) ^ 2) ≤ Real.exp ε := by
  let q := averagedMask Q
  have h : (∑ v, (q.density v) ^ 2) ≤ ∑ v, Real.exp ε * q.density v := by
    apply Finset.sum_le_sum
    intro v _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (averagedMask_density_bounds Q ε hp v).2
      (mul_nonneg (Nat.cast_nonneg _) (q.nonneg v))
  rw [← Finset.mul_sum] at h
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Row T)))
  calc
    uniformMean (fun v => (q.density v) ^ 2) ≤
        (Real.exp ε * ∑ v, q.density v) / (Fintype.card (Row T) : ℝ) := hh
    _ = Real.exp ε := by
      rw [mul_div_assoc]
      change Real.exp ε * uniformMean q.density = Real.exp ε
      rw [q.uniformMean_density, mul_one]

private theorem sum_mask_marginal (Q : Channel T) (μ : Fin T → ℝ) (h : Calibrated Q μ)
    (x : Row T) (t : Fin T) :
    ∑ u, Q.weight x (maskWith x u) * sign (u t) = μ t := by
  have he := Fintype.sum_equiv (maskEquiv x)
    (fun u => Q.weight x (maskWith x u) * sign (u t))
    (fun y => Q.weight x y * sign (maskWith x y t)) (fun u => by
      change _ = Q.weight x (maskWith x u) * sign (maskWith x (maskWith x u) t)
      rw [maskWith_involutive x u])
  rw [he]
  calc
    ∑ y, Q.weight x y * sign (maskWith x y t) =
        (∑ y, Q.weight x y * sign (y t)) * sign (x t) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [sign_maskWith]
      ring
    _ = μ t := by
      rw [(h t).2 x]
      cases x t <;> simp [sign]

theorem averagedMask_gain (Q : Channel T) (μ : Fin T → ℝ) (h : Calibrated Q μ) (t : Fin T) :
    (averagedMask Q).gain t = μ t := by
  calc
    _ = (∑ u, ∑ x, Q.weight x (maskWith x u) * sign (u t)) / (Fintype.card (Row T) : ℝ) := by
      simp only [averagedMask, MaskLaw.gain, uniformMean, div_mul_eq_mul_div,
        ← Finset.sum_div, Finset.sum_mul]
    _ = μ t := by
      rw [Finset.sum_comm]
      simp [sum_mask_marginal Q μ h]

end Paper