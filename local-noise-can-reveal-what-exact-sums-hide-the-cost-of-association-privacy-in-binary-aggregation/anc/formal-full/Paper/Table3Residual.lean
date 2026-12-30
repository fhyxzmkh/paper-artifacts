import Paper.Table3ProductMoments
import Paper.ApproxCurveArithmetic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- Integer sum of absolute layer mass corrections, including all clamped layers. -/
def table3ResidualL1Numer (T h : ℕ) (corrections : List (ℕ × ℤ)) : ℤ :=
  table3LayerSum T (fun i count raw =>
    |(count : ℤ) * ((table3ClipNumer T h raw : ℤ) - raw) +
      table3CorrectionAt corrections i|) (T+1) 0 1 (table3RawNumer T h 0)

theorem table3ResidualL1Numer_eq (T h : ℕ) (corrections : List (ℕ × ℤ)) :
    table3ResidualL1Numer T h corrections =
      ∑ i ∈ Finset.range (T+1),
        |table3CorrectedMass T h corrections i - (T.choose i : ℤ) * (table3RawNumer T h i : ℤ)| := by
  unfold table3ResidualL1Numer
  have hs := table3LayerSum_eq (T := T) (h := h) (len := T+1) (i := 0)
    (fun i count raw => |(count : ℤ) * ((table3ClipNumer T h raw : ℤ) - raw) +
      table3CorrectionAt corrections i|) (by omega)
  simp only [Nat.choose_zero_right, Nat.zero_add] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold table3CorrectedMass
  ring

theorem table3_product_density_upper {T : ℕ} (hT : 0 < T) :
    (1 + 6 / (T : ℝ))^T ≤ 404 := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have ha : 1 + 6 / (T : ℝ) ≤ Real.exp (6 / T) := by
    simpa [add_comm] using Real.add_one_le_exp (6 / (T : ℝ))
  have hb : (0 : ℝ) ≤ 1 + 6 / (T : ℝ) := by positivity
  calc
    _ ≤ Real.exp (6 / (T : ℝ))^T := pow_le_pow_left₀ hb ha _
    _ = Real.exp 6 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hT'.ne']
    _ ≤ 404 := (exp_le_approxCertRatio 6).trans (by norm_num [approxExpNumerator, approxExpDenominator])

theorem table3_residual_L1 {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) {q : MaskLaw T}
    (hq : ∀ u, q.density u = table3CorrectedDensity T h corrections (layerIndex u))
    (hμ : ∀ _ : Fin T, 0 ≤ 6 / (T : ℝ) ∧ 6 / (T : ℝ) ≤ 1) :
    uniformMean (fun u => |q.density u - (productMask (fun _ => 6 / (T : ℝ)) hμ).density u|) =
      (table3ResidualL1Numer T h corrections : ℝ) / ((7 * table3DensityScale T h * 2^T : ℕ) : ℝ) := by
  have hT' : 0 < T := by omega
  have hD : 0 < ((7 * table3DensityScale T h : ℕ) : ℝ) := by
    unfold table3DensityScale
    positivity
  let f (k : Fin (T+1)) := |table3CorrectedDensity T h corrections k - table3ProductDensity T h k.val|
  have hterm (k : Fin (T+1)) : (T.choose k.val : ℝ) * f k =
      |(table3CorrectedMass T h corrections k.val : ℝ) -
        (T.choose k.val : ℝ) * (table3RawNumer T h k.val : ℝ)| / ((7 * table3DensityScale T h : ℕ) : ℝ) := by
    unfold f
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (T.choose k.val)), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (T.choose k.val)), mul_sub,
      table3CorrectedDensity_weighted hT', table3ProductDensity, ← mul_div_assoc, ← sub_div,
      abs_div, abs_of_pos hD]
  unfold uniformMean
  simp_rw [hq, table3ProductMask_density (h := h) hT hμ]
  change (∑ u : Row T, f (layerIndex u)) / _ = _
  rw [sum_by_layers f]
  simp_rw [hterm]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i =>
    |(table3CorrectedMass T h corrections i : ℝ) - (T.choose i : ℝ) * table3RawNumer T h i|)]
  rw [table3ResidualL1Numer_eq, cube_card]
  push_cast
  rw [div_div]

theorem table3_residual_L2_le {T h KN KD AN AD : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) {q : MaskLaw T}
    (hq : ∀ u, q.density u = table3CorrectedDensity T h corrections (layerIndex u))
    (hb : table3NodeBoundsCheck T h corrections = true)
    (hμ : ∀ _ : Fin T, 0 ≤ 6 / (T : ℝ) ∧ 6 / (T : ℝ) ≤ 1)
    (hKD : 0 < KD) (hAD : 0 < AD)
    (hK : (7 : ℝ) ≤ (KN : ℝ) / KD)
    (hP : (1 + 6 / (T : ℝ))^T ≤ (KN : ℝ) / KD + 1/7)
    (hNum : (KN : ℤ) * AD * table3ResidualL1Numer T h corrections ≤
      (AN : ℤ) * KD * (7 * (table3DensityScale T h : ℤ) * 2^T)) :
    uniformMean (fun u => (q.density u - (productMask (fun _ => 6 / (T : ℝ)) hμ).density u)^2) ≤
      (AN : ℝ) / AD := by
  let p := productMask (fun _ => 6 / (T : ℝ)) hμ
  let K : ℝ := (KN : ℝ) / KD
  have hT' : 0 < T := by omega
  have hT'' : 0 < (T : ℝ) := by exact_mod_cast hT'
  have hw (u : Row T) : |q.density u - p.density u| ≤ K := by
    have hq' := table3CorrectedDensity_bounds hT' hb (layerIndex u)
    rw [← hq u] at hq'
    have hk : (layerIndex u).val ≤ T := Nat.le_of_lt_succ (layerIndex u).isLt
    have hμ' : (6 : ℝ) / T ≤ 1 := (div_le_one hT'').2 (by exact_mod_cast hT)
    have hp0 : 0 ≤ p.density u := by
      unfold MaskLaw.density
      exact mul_nonneg (Nat.cast_nonneg _) (p.nonneg u)
    have hp1 : p.density u ≤ K + 1/7 := by
      unfold p
      rw [table3ProductMask_density (h := h) hT hμ, table3ProductDensity_eq hT hk]
      refine le_trans ?_ hP
      calc
        _ ≤ (1 + 6 / (T : ℝ))^(layerIndex u).val *
            (1 + 6 / (T : ℝ))^(T-(layerIndex u).val) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_left₀ (sub_nonneg.mpr hμ')
          linarith [show 0 ≤ (6 : ℝ) / T by positivity]
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]
    exact abs_le.mpr ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
  have hu (u : Row T) : (q.density u - p.density u)^2 ≤ K * |q.density u - p.density u| := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hw u) (abs_nonneg _)
  calc
    _ ≤ K * uniformMean (fun u => |q.density u - p.density u|) := by
      unfold uniformMean
      rw [← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hu u) (Nat.cast_nonneg _)
    _ = K * ((table3ResidualL1Numer T h corrections : ℝ) /
        ((7 * table3DensityScale T h * 2^T : ℕ) : ℝ)) := by
      rw [table3_residual_L1 hT hq hμ]
    _ ≤ _ := by
      have hd : 0 < ((7 * table3DensityScale T h * 2^T : ℕ) : ℝ) := by
        unfold table3DensityScale
        positivity
      have hdK : 0 < (KD : ℝ) := by exact_mod_cast hKD
      have hdA : 0 < (AD : ℝ) := by exact_mod_cast hAD
      unfold K
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (mul_pos hdK hd) hdA).2
      push_cast
      have hNum' : (KN : ℝ) * AD * (table3ResidualL1Numer T h corrections : ℝ) ≤
          (AN : ℝ) * KD * (7 * (table3DensityScale T h : ℝ) * 2^T) := by exact_mod_cast hNum
      convert hNum' using 1 <;> ring

end Paper
