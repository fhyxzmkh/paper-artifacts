import Paper.MixedCumulants
import Paper.MixedAverage
import Paper.SwapProjectionBound
import Paper.ReplicatedSwap

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T j : ℕ}

theorem coloredRow_replaceBit (c : Fin T → Fin j) (r : Row T) (d : Fin j) (b b' : Row j) :
    coloredRow c r (replaceBit d b b') =
      exchangeRow (colorClass c d) (coloredRow c r b) (coloredRow c r b') := by
  funext t
  by_cases ht : c t = d <;> simp [coloredRow, replaceBit, exchangeRow, maskWith, ht]

theorem projectionMoment_one_calibrated (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) (v : Fin T → ℝ) (x : Row T) :
    projectionMoment (Q.weight x) (rowProjection v) 1 = ∑ t, v t * μ t * sign (x t) := by
  simp only [projectionMoment, pow_one, rowProjection, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_left_comm (Q.weight x _) (v t), ← Finset.mul_sum, (hcal t).2 x, mul_assoc]

theorem projectionMoment_one_colored (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) (c : Fin T → Fin j) (r : Row T) (b : Row j) :
    projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) 1 =
      ∑ d : Fin j, (∑ t ∈ colorClass c d, μ t/Real.sqrt T)*sign (b d) := by
  rw [projectionMoment_one_calibrated Q hcal]
  have hh : ∀ t, fairDirection r t * μ t * sign (coloredRow c r b t) =
      (μ t/Real.sqrt T)*sign (b (c t)) := by
    intro t
    unfold fairDirection coloredRow
    rw [sign_maskWith]
    simp only [Function.comp_apply]
    have hs : sign (r t)^2 = 1 := by cases r t <;> norm_num [sign]
    calc
      _ = μ t / Real.sqrt T * sign (b (c t)) * sign (r t)^2 := by ring
      _ = _ := by rw [hs,mul_one]
  simp only [hh, Finset.sum_mul, colorClass, Finset.sum_filter]
  rw [Finset.sum_comm]
  symm
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (c t)]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

theorem projectionMoment_normalizedDirection (Q : Channel T) (v : Fin T → ℝ) (K ℓ : ℕ) (x : Row T) :
    projectionMoment (Q.weight x) (rowProjection (normalizedDirection Q v K)) ℓ =
      projectionMoment (Q.weight x) (rowProjection v) ℓ / (projectionScale Q v K)^ℓ := by
  simp only [projectionMoment, rowProjection_normalizedDirection, div_pow, ← mul_div_assoc,
    ← Finset.sum_div]

theorem walshCoeff_linear_signs_singleton (a : Fin j → ℝ) (d : Fin j) :
    walshCoeff (fun b : Row j => ∑ t, a t*sign (b t)) {d} = a d := by
  rw [walshCoeff_finset_sum]
  have h (t : Fin j) : walshCoeff (fun b : Row j => a t*sign (b t)) {d} =
      if t = d then a t else 0 := by
    rw [show (fun b : Row j => a t * sign (b t)) = (fun b => a t * walshChar {t} b) from
      funext (fun b => (congrArg (a t * ·) (walshChar_singleton t b)).symm),
      walshCoeff_const_mul, walshCoeff_char]
    by_cases ht : t = d
    · simp [ht]
    · simp [ht]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def affineReplacementConstant (j : ℕ) (R e : ℝ) : ℝ :=
  (j : ℝ)^j * j * ((2 : ℝ)^j*e) * ((j : ℝ)+1)^j * (j.factorial : ℝ) * (1+2*R)^j

/-- The full original-scale color moment at fixed fair signs, retaining the
zero-scale case and charging exactly the j-th power of the normalizer. -/
theorem coloredProjection_walsh_error (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) {ε : ℝ} (hQ : PureLDP Q ε)
    (c : Fin T → Fin j) (r : Row T) (hj : 0 < j) {K : ℕ} (hK : j ≤ K)
    {e : ℝ} (he : 0 ≤ e)
    (hswap : 0 < projectionScale Q (fairDirection r) K →
      ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → ∀ d : Fin j, ∀ b b' : Row j,
        |swapDifference (fun b => projectionCumulant (Q.weight (coloredRow c r b))
          (rowProjection (normalizedDirection Q (fairDirection r) K)) ℓ) d b b'| ≤ e) :
    |walshCoeff (fun b => projectionMoment (Q.weight (coloredRow c r b))
        (rowProjection (fairDirection r)) j) Finset.univ - coloredIdealMoment c μ| ≤
      affineReplacementConstant j (Real.exp ε) e * (projectionScale Q (fairDirection r) K)^j := by
  classical
  let v := fairDirection r
  let L := projectionScale Q v K
  let p (b : Row j) := Q.weight (coloredRow c r b)
  let a (d : Fin j) := ∑ t ∈ colorClass c d, μ t/Real.sqrt T
  have ha₀ (b : Row j) : projectionMoment (p b) (rowProjection v) 1 =
      ∑ d, a d*sign (b d) := projectionMoment_one_colored Q hcal c r b
  have hK' : 0 < K := hj.trans_le hK
  have hL₀ : 0 ≤ L := projectionScale_nonneg Q v K
  by_cases hL : 0 < L
  · let z := rowProjection (normalizedDirection Q v K)
    have ha (b : Row j) : projectionMoment (p b) z 1 = ∑ d, (a d/L)*sign (b d) := by
      change projectionMoment (Q.weight (coloredRow c r b)) z 1 = _
      rw [projectionMoment_normalizedDirection, pow_one]
      change projectionMoment (p b) (rowProjection v) 1 / L = _
      rw [ha₀, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      rw [div_mul_eq_mul_div]
    have hh := full_projectionMoment_walsh_bound p z (fun d => a d/L) (fun b => Q.mass (coloredRow c r b))
      ha (show 1 ≤ 1+2*Real.exp ε from le_add_of_nonneg_right (by positivity)) he
      (fun ℓ hℓ hj' b => projectionCumulant_norm_bound (p b) z (Q.mass _)
        (Q.nonneg _) (Real.exp_nonneg ε) hℓ (fun k hk hkl =>
        normalizedDirection_absMoment_le Q v hQ hK' ((hkl.trans hj').trans hK) hL _))
      (fun ℓ hℓ hj' I hI => nonaffine_walshCoeff_bound_of_swaps _
        I hI e (hswap hL ℓ hℓ hj'))
    have hpow : 0 < L^j := pow_pos hL _
    have hU : (fun b => projectionMoment (p b) (rowProjection v) j) =
        fun b => L^j*projectionMoment (p b) z j := by
      funext b
      change projectionMoment (Q.weight (coloredRow c r b)) (rowProjection v) j =
        L^j*projectionMoment (Q.weight (coloredRow c r b)) z j
      rw [projectionMoment_normalizedDirection]
      change _ = L^j * (projectionMoment (p b) (rowProjection v) j / L^j)
      rw [mul_comm (L^j), div_mul_cancel₀ _ hpow.ne']
    have hI : coloredIdealMoment c μ = L^j*((j.factorial : ℝ)*∏ d, a d/L) := by
      unfold coloredIdealMoment
      change (j.factorial : ℝ)*(∏ d, a d) = _
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    change |walshCoeff (fun b => projectionMoment (p b) (rowProjection v) j) Finset.univ -
      coloredIdealMoment c μ| ≤ _
    rw [hU, hI, walshCoeff_const_mul, ← mul_sub, abs_mul, abs_of_pos hpow]
    exact (mul_le_mul_of_nonneg_left hh hpow.le).trans_eq (by
      change _ = affineReplacementConstant j (Real.exp ε) e * L^j
      rw [mul_comm]
      rfl)
  · have hz : L = 0 := le_antisymm (le_of_not_gt hL) hL₀
    have hmoment (b : Row j) (k : ℕ) (hk : 0 < k) : projectionMoment (p b) (rowProjection v) k = 0 := by
      unfold projectionMoment
      apply Finset.sum_eq_zero
      intro y _
      by_cases hp : 0 < p b y
      · have hzero := zero_projectionScale_on_support Q v hK' hQ hz hp
        rw [hzero, zero_pow hk.ne', mul_zero]
      · rw [show p b y = 0 from le_antisymm (le_of_not_gt hp) (Q.nonneg _ _),zero_mul]
    have hlin : (fun b : Row j => ∑ d, a d*sign (b d)) = fun _ => 0 := by
      funext b
      rw [← ha₀ b, hmoment b 1 (by norm_num)]
    have hzero (d : Fin j) : a d = 0 := by
      rw [← walshCoeff_linear_signs_singleton a d, hlin]
      simp [walshCoeff,rawWalsh]
    have hid : coloredIdealMoment c μ = 0 := by
      unfold coloredIdealMoment
      change (j.factorial : ℝ)*(∏ d, a d) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0,hj⟩ : Fin j)) (hzero _), mul_zero]
    change |walshCoeff (fun b => projectionMoment (p b) (rowProjection v) j) Finset.univ -
      coloredIdealMoment c μ| ≤ affineReplacementConstant j (Real.exp ε) e * L^j
    rw [show (fun b => projectionMoment (p b) (rowProjection v) j) = fun _ => 0 from
      funext (fun b => hmoment b j hj), hid, hz, zero_pow hj.ne',mul_zero]
    simp [walshCoeff,rawWalsh]

end Paper

