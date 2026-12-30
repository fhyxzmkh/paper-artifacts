import Paper.Irregular
import Paper.ScoreFinite

open scoped Interval
open MeasureTheory

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

section ProductMoments

variable {α : Type*} [Fintype α]

private theorem prodLaw_expect_factor (p : α → ℝ) (f : Fin n → α → ℝ) :
    (∑ y : Fin n → α, (∏ i, p (y i)) * ∏ i, f i (y i)) =
      ∏ i, ∑ z, p z * f i z := by
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private theorem prodLaw_expect_one (p f : α → ℝ) (hpm : ∑ z, p z = 1) (i : Fin n) :
    ∑ y : Fin n → α, (∏ j, p (y j)) * f (y i) = ∑ z, p z * f z := by
  classical
  have hb (j : Fin n) : (∑ z, p z * (if j = i then f z else 1)) =
      if j = i then (∑ z, p z * f z) else 1 := by
    by_cases h : j = i <;> simp [h, hpm]
  simpa only [hb, Fintype.prod_ite_eq'] using
    prodLaw_expect_factor p (fun j z => if j = i then f z else 1)

private theorem prodLaw_expect_pair_zero (p f : α → ℝ) (hf : ∑ z, p z * f z = 0)
    (i j : Fin n) (hij : i ≠ j) :
    ∑ y : Fin n → α, (∏ k, p (y k)) * (f (y i) * f (y j)) = 0 := by
  classical
  let g (k : Fin n) (z : α) := (if k = i then f z else 1) * (if k = j then f z else 1)
  have h : (∏ k, ∑ z, p z * g k z) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hij, hf])
  have he := (prodLaw_expect_factor p g).trans h
  simpa only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq'] using he

private theorem prodLaw_expect_sum_zero (p f : α → ℝ)
    (hpm : ∑ z, p z = 1) (hf : ∑ z, p z * f z = 0) :
    ∑ y : Fin n → α, (∏ j, p (y j)) * (∑ i, f (y i)) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prodLaw_expect_one p f hpm, hf, Finset.sum_const_zero]

private theorem prodLaw_expect_sum_sq (p f : α → ℝ)
    (hpm : ∑ z, p z = 1) (hf : ∑ z, p z * f z = 0) :
    ∑ y : Fin n → α, (∏ j, p (y j)) * (∑ i, f (y i)) ^ 2 =
      (n : ℝ) * ∑ z, p z * f z ^ 2 := by
  classical
  have hpair (i j : Fin n) :
      (∑ y : Fin n → α, (∏ k, p (y k)) * (f (y i) * f (y j))) =
        if i = j then (∑ z, p z * f z ^ 2) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [eq_self, ite_true, pow_two]
      exact prodLaw_expect_one p (fun z => f z * f z) hpm i
    · rw [ite_eq_right hij]
      exact prodLaw_expect_pair_zero p f hf i j hij
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ y : Fin n → α,
        (∏ k, p (y k)) * (f (y i) * f (y j)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ProductMoments

private theorem hasDerivAt_prod_relative {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (score : ι → ℝ) (θ : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i θ * score i) θ) :
    HasDerivAt (fun z => ∏ i ∈ s, f i z)
      ((∏ i ∈ s, f i θ) * ∑ i ∈ s, score i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty, mul_zero] using hasDerivAt_const θ (1 : ℝ)
  | insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert hi'.mul hs using 1
    ring

private noncomputable def reportScore (Q : Channel T) (t : Fin T) (θ : ℝ) (y : Row T) : ℝ :=
  posteriorBias Q t y / (1 + θ * posteriorBias Q t y)

private theorem reportScore_den_pos (Q : Channel T) (t : Fin T) {θ : ℝ}
    (hθ : |θ| < 1) (y : Row T) : 0 < 1 + θ * posteriorBias Q t y := by
  have hb := abs_le.mpr (posteriorBias_mem_Icc Q t y)
  have hm := mul_le_of_le_one_right (abs_nonneg θ) hb
  rw [← abs_mul] at hm
  linarith only [hθ, hm, neg_abs_le (θ * posteriorBias Q t y)]

private theorem reportScore_mul_mass (Q : Channel T) (t : Fin T) {θ : ℝ} (hθ : |θ| < 1)
    (y : Row T) : tiltedOutputMass Q t θ y * reportScore Q t θ y =
      uniformAverage Q y * posteriorBias Q t y := by
  rw [tiltedOutputMass_eq, reportScore]
  field_simp [(reportScore_den_pos Q t hθ y).ne']

private theorem reportScore_mean_zero (Q : Channel T) (t : Fin T) {θ : ℝ} (hθ : |θ| < 1) :
    ∑ y, tiltedOutputMass Q t θ y * reportScore Q t θ y = 0 := by
  simp only [reportScore_mul_mass Q t hθ]
  have hs := tiltedOutputMass_sum Q t 1
  simp only [tiltedOutputMass_eq, one_mul, mul_add, mul_one,
    Finset.sum_add_distrib, uniformAverage_sum] at hs
  linarith only [hs]

private theorem reportScore_sq_expect (Q : Channel T) (t : Fin T) {θ : ℝ} (hθ : |θ| < 1) :
    ∑ y, tiltedOutputMass Q t θ y * reportScore Q t θ y ^ 2 =
      tiltedReportInformation Q t θ := by
  unfold tiltedReportInformation
  apply Finset.sum_congr rfl
  intro y _
  rw [tiltedOutputMass_eq, reportScore]
  by_cases hP : uniformAverage Q y = 0
  · simp [hP]
  · field_simp [hP, (reportScore_den_pos Q t hθ y).ne']

private theorem tiltedOutputMass_hasDerivAt (Q : Channel T) (t : Fin T) {θ : ℝ}
    (hθ : |θ| < 1) (y : Row T) :
    HasDerivAt (fun u => tiltedOutputMass Q t u y)
      (tiltedOutputMass Q t θ y * reportScore Q t θ y) θ := by
  rw [reportScore_mul_mass Q t hθ, show (fun u => tiltedOutputMass Q t u y) =
      fun u => uniformAverage Q y * (1 + u * posteriorBias Q t y) from funext fun _ =>
        tiltedOutputMass_eq Q t _ y]
  simpa using (((hasDerivAt_id θ).mul_const (posteriorBias Q t y)).const_add 1).const_mul
    (uniformAverage Q y)

noncomputable def reportProductMass (Q : Channel T) (t : Fin T) (θ : ℝ)
    (y : Matrix n T) : ℝ := ∏ i, tiltedOutputMass Q t θ (y i)

private noncomputable def reportLikelihood (Q : Channel T) (n : ℕ) (t : Fin T)
    {a : ℝ} (ha : a < 1) : Score.FiniteLikelihood (Matrix n T) a where
  mass := reportProductMass Q t
  score θ y := ∑ i, reportScore Q t θ (y i)
  mass_derivative θ hθ y := by
    exact hasDerivAt_prod_relative Finset.univ
      (fun i u => tiltedOutputMass Q t u (y i))
      (fun i => reportScore Q t θ (y i)) θ (fun i _ =>
        tiltedOutputMass_hasDerivAt Q t ((abs_le.mpr hθ).trans_lt ha) (y i))
  mass_nonneg θ hθ y :=
    Finset.prod_nonneg fun i _ => tiltedOutputMass_nonneg Q t
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (y i)
  mass_sum θ _ := by
    unfold reportProductMass
    rw [← Fintype.prod_sum]
    simp only [tiltedOutputMass_sum, Finset.prod_const_one]
  score_continuous y := by
    apply continuousOn_finsetSum
    intro i _
    have hd : Continuous (fun θ : ℝ => 1 + θ * posteriorBias Q t (y i)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (continuous_const : Continuous (fun _ : ℝ => posteriorBias Q t (y i))).continuousOn.div
      hd.continuousOn (fun θ hθ =>
        (reportScore_den_pos Q t ((abs_le.mpr hθ).trans_lt ha) (y i)).ne')
  score_mean_zero θ hθ :=
    prodLaw_expect_sum_zero (tiltedOutputMass Q t θ) (reportScore Q t θ)
      (tiltedOutputMass_sum Q t θ) (reportScore_mean_zero Q t ((abs_le.mpr hθ).trans_lt ha))

theorem reportLikelihood_information_eq (Q : Channel T) (n : ℕ) (t : Fin T) {a : ℝ}
    (ha : a < 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) :
    ∑ y, (reportLikelihood Q n t ha).mass θ y *
        ((reportLikelihood Q n t ha).score θ y) ^ 2 =
      (n : ℝ) * tiltedReportInformation Q t θ := by
  have hθ' := (abs_le.mpr hθ).trans_lt ha
  have hp := prodLaw_expect_sum_sq (n := n) (tiltedOutputMass Q t θ) (reportScore Q t θ)
    (tiltedOutputMass_sum Q t θ) (reportScore_mean_zero Q t hθ')
  rw [reportScore_sq_expect Q t hθ'] at hp
  exact hp

private noncomputable def rawProductMass (t : Fin T) (θ : ℝ) (x : Matrix n T) : ℝ :=
  ∏ i, tiltedInputMass t θ (x i)

private theorem rawProductMass_nonneg (t : Fin T) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (x : Matrix n T) : 0 ≤ rawProductMass t θ x :=
  Finset.prod_nonneg fun i _ => tiltedInputMass_nonneg t hθ (x i)

private theorem rawProductMass_sum (t : Fin T) (θ : ℝ) :
    ∑ x : Matrix n T, rawProductMass t θ x = 1 := by
  unfold rawProductMass
  rw [← Fintype.prod_sum]
  simp only [tiltedInputMass_sum, Finset.prod_const_one]

private theorem sum_sign_fiber (t : Fin T) (b : Bool) :
    (∑ x : Row T, if x t = b then (1 : ℝ) else 0) = (Fintype.card (Row T) : ℝ) / 2 := by
  have hs : ∑ x : Row T, sign (x t) = 0 := by
    simpa only [walshChar_singleton, walshChar_empty, mul_one,
      ite_eq_right (Finset.singleton_nonempty t).ne_empty] using walshChar_orthogonal {t} ∅
  have hterm (x : Row T) :
      (if x t = b then (1 : ℝ) else 0) = (1 + sign b * sign (x t)) / 2 := by
    cases b <;> cases x t <;> norm_num [sign]
  simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem tiltedInputMass_sign_fiber (t : Fin T) (θ : ℝ) (b : Bool) :
    (∑ x : Row T, if x t = b then tiltedInputMass t θ x else 0) =
      ScalarRisk.transition θ true b := by
  have hN : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hterm (x : Row T) : (if x t = b then tiltedInputMass t θ x else 0) =
      (if x t = b then 1 else 0) * ((1 + θ * sign b) / (Fintype.card (Row T) : ℝ)) := by
    by_cases hx : x t = b <;> simp [hx, tiltedInputMass]
  simp only [hterm, ← Finset.sum_mul, sum_sign_fiber]
  have he : (Fintype.card (Row T) : ℝ) / 2 * ((1 + θ * sign b) / (Fintype.card (Row T) : ℝ)) =
      (1 + θ * sign b) / 2 := by field_simp
  rw [he]
  cases b
  · change (1 + θ * (-1)) / 2 = (1 - θ) / 2
    ring
  · change (1 + θ * 1) / 2 = (1 + θ) / 2
    ring

private theorem rawProductMass_sign_fiber (t : Fin T) (θ : ℝ) (u : ScalarRisk.Bits n) :
    (∑ x : Matrix n T, if (fun i => x i t) = u then rawProductMass t θ x else 0) =
      signSampleMass n θ u := by
  classical
  let p (i : Fin n) (x : Row T) := if x t = u i then tiltedInputMass t θ x else 0
  have hpoint (x : Matrix n T) : (if (fun i => x i t) = u then rawProductMass t θ x else 0) =
      ∏ i, p i (x i) := by
    by_cases h : (fun i => x i t) = u
    · have hi (i : Fin n) : x i t = u i := congrFun h i
      simp [hi, p, rawProductMass]
    · rw [ite_eq_right h]
      have hex : ∃ i, x i t ≠ u i := by
        by_contra! hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  simp only [p, tiltedInputMass_sign_fiber, signSampleMass, ScalarRisk.bitWeight]

private theorem rawProductMass_expect_signs (t : Fin T) (θ : ℝ) (f : ScalarRisk.Bits n → ℝ) :
    ∑ x : Matrix n T, rawProductMass t θ x * f (fun i => x i t) =
      ∑ u, signSampleMass n θ u * f u := by
  classical
  calc
    _ = ∑ x : Matrix n T, ∑ u : ScalarRisk.Bits n,
          (if (fun i => x i t) = u then rawProductMass t θ x else 0) * f u := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, rawProductMass_sign_fiber]

private noncomputable def matrixSignTarget (x : Matrix n T) (t : Fin T) : ℝ :=
  2 * fractionPos x t - 1

private theorem matrixSignTarget_eq (x : Matrix n T) (t : Fin T) :
    matrixSignTarget x t = empiricalSignMean (fun i => x i t) := by
  unfold matrixSignTarget empiricalSignMean fractionPos
  change 2 * ((countPos x t : ℝ) / n) - 1 = 2 * (countPos x t : ℝ) / n - 1
  ring

private theorem rawProductMass_target_mse (t : Fin T) (θ : ℝ) (hn : 0 < n) :
    ∑ x : Matrix n T, rawProductMass t θ x * (matrixSignTarget x t - θ) ^ 2 =
      (1 - θ ^ 2) / (n : ℝ) := by
  simp only [matrixSignTarget_eq]
  rw [rawProductMass_expect_signs t θ (fun u => (empiricalSignMean u - θ) ^ 2),
    empiricalSignMean_meanSquared hn θ]

private theorem reportProductMass_eq_sum (Q : Channel T) (t : Fin T) (θ : ℝ) (y : Matrix n T) :
    reportProductMass Q t θ y = ∑ x, rawProductMass t θ x * outputWeight Q x y := by
  classical
  unfold reportProductMass tiltedOutputMass rawProductMass outputWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

private theorem sq_sub_via (d e θ ρ : ℝ) (hρ : 0 < ρ) :
    (d - θ) ^ 2 ≤ (1 + ρ) * (d - e) ^ 2 + (1 + ρ⁻¹) * (e - θ) ^ 2 := by
  apply (mul_le_mul_iff_of_pos_left hρ).1
  have hinv : ρ * (1 + ρ⁻¹) = ρ + 1 := by rw [mul_add, mul_one, mul_inv_cancel₀ hρ.ne']
  calc
    _ ≤ ρ * ((1 + ρ) * (d - e) ^ 2) + (ρ + 1) * (e - θ) ^ 2 := by
      nlinarith only [sq_nonneg (ρ * (d - e) - (e - θ))]
    _ = _ := by rw [mul_add, ← mul_assoc ρ (1 + ρ⁻¹), hinv]

theorem reportTarget_loss_bound (Q : Channel T) (t : Fin T) {θ ρ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hρ : 0 < ρ) (hn : 0 < n)
    (d : JointDecoder n T) :
    (∑ y : Matrix n T, reportProductMass Q t θ y * (2 * d t (counts y) - 1 - θ) ^ 2) ≤
      4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) / (n : ℝ) := by
  let e := fun y : Matrix n T => 2 * d t (counts y) - 1
  let M := fun x : Matrix n T => matrixSignTarget x t
  have hρ₁ : 0 ≤ 1 + ρ := by linarith
  have hρ₂ : 0 ≤ 1 + ρ⁻¹ := by positivity
  have hinner (x : Matrix n T) : ∑ y, outputWeight Q x y * (e y - θ) ^ 2 ≤
      4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) * (M x - θ) ^ 2 := by
    have hloss : ∑ y, outputWeight Q x y * (e y - M x) ^ 2 = 4 * loss Q x t (d t) := by
      rw [loss, expect_eq_sum_outputWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      dsimp [e, M, matrixSignTarget]
      ring
    have hm : (∑ y, outputWeight Q x y * (M x - θ) ^ 2) = (M x - θ) ^ 2 := by
      rw [← Finset.sum_mul, outputWeight_sum, one_mul]
    calc
      _ ≤ ∑ y, outputWeight Q x y * ((1 + ρ) * (e y - M x) ^ 2 +
          (1 + ρ⁻¹) * (M x - θ) ^ 2) := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (sq_sub_via (e y) (M x) θ ρ hρ)
          (outputWeight_nonneg Q x y)
      _ = (1 + ρ) * (∑ y, outputWeight Q x y * (e y - M x) ^ 2) +
          (1 + ρ⁻¹) * (∑ y, outputWeight Q x y * (M x - θ) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ ≤ _ := by
        rw [hloss, hm]
        have hd := mul_le_mul_of_nonneg_left (loss_le_worstLoss Q d x t) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hρ₁)
        linarith only [hd]
  calc
    _ = ∑ x : Matrix n T, rawProductMass t θ x * ∑ y, outputWeight Q x y * (e y - θ) ^ 2 := by
      simp only [reportProductMass_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum, mul_assoc, e]
    _ ≤ ∑ x : Matrix n T, rawProductMass t θ x *
        (4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) * (M x - θ) ^ 2) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x)
        (rawProductMass_nonneg t hθ x)
    _ = (∑ x : Matrix n T, rawProductMass t θ x) * (4 * (1 + ρ) * worstLoss Q d) +
        (1 + ρ⁻¹) * ∑ x : Matrix n T, rawProductMass t θ x * (M x - θ) ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      rw [rawProductMass_sum, one_mul]
      change 4 * (1 + ρ) * worstLoss Q d +
        (1 + ρ⁻¹) * (∑ x : Matrix n T, rawProductMass t θ x * (matrixSignTarget x t - θ) ^ 2)
        ≤ _
      rw [rawProductMass_target_mse t θ hn, ← mul_div_assoc]
      gcongr
      nlinarith only [sq_nonneg θ, hρ₂, mul_nonneg hρ₂ (sq_nonneg θ)]

/-- Localized information lower bound for the finite pure-LDP report law. -/
theorem jointRisk_local_prior_lower (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hn : 0 < n) (hT : 0 < T) {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ) :
    (((n : ℝ) * posteriorVarianceBound ε / ((T : ℝ) * (1 - a)) + Real.pi ^ 2 / a ^ 2)⁻¹ -
      (1 + ρ⁻¹) / (n : ℝ)) / (4 * (1 + ρ)) ≤ jointRisk n Q := by
  obtain ⟨t, ht⟩ := exists_tiltedReportInformation_le Q hQ hT
  let L := reportLikelihood Q n t ha'
  let U := (n : ℝ) * posteriorVarianceBound ε / ((T : ℝ) * (1 - a))
  have hU : 0 ≤ U := by
    unfold U posteriorVarianceBound
    positivity
  have hInfo (θ : ℝ) (hθ : θ ∈ Set.Icc (-a) a) : ∑ y, L.mass θ y * (L.score θ y) ^ 2 ≤ U := by
    have habs := abs_le.mpr hθ
    rw [reportLikelihood_information_eq Q n t ha' hθ]
    have hh := ht θ (habs.trans_lt ha')
    calc
      _ ≤ (n : ℝ) * (posteriorVarianceBound ε / ((T : ℝ) * (1 - |θ|))) :=
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ U := by
        dsimp [U]
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by
          unfold posteriorVarianceBound
          positivity))
        · exact mul_pos (by exact_mod_cast hT) (sub_pos.2 ha')
        · exact mul_le_mul_of_nonneg_left (sub_le_sub_left habs 1) (Nat.cast_nonneg _)
  apply le_ciInf
  intro d
  let e := fun y : Matrix n T => 2 * d t (counts y) - 1
  let bound := 4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) / (n : ℝ)
  have hBound (θ : ℝ) (hθ : θ ∈ Set.Icc (-a) a) :
      ∑ y, L.mass θ y * (e y - θ) ^ 2 ≤ bound :=
    reportTarget_loss_bound Q t ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hρ hn d
  have horder : -a ≤ a := by linarith
  have hc : ContinuousOn (fun θ => Score.priorAmplitude a θ ^ 2 *
      (∑ y, L.mass θ y * (e y - θ) ^ 2)) (Set.Icc (-a) a) := by
    refine (Score.continuous_priorAmplitude a).continuousOn.pow 2 |>.mul ?_
    apply continuousOn_finsetSum
    intro y _
    have hm : ContinuousOn (fun θ => L.mass θ y) (Set.Icc (-a) a) :=
      fun θ hθ => (L.mass_derivative θ hθ y).continuousAt.continuousWithinAt
    exact hm.mul ((continuous_const.sub continuous_id).continuousOn.pow 2)
  have hfi : IntervalIntegrable (fun θ => Score.priorAmplitude a θ ^ 2 *
      (∑ y, L.mass θ y * (e y - θ) ^ 2)) volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    exact hc
  have hgi : IntervalIntegrable (fun θ => Score.priorAmplitude a θ ^ 2 * bound) volume (-a) a :=
    (((Score.continuous_priorAmplitude a).pow 2).mul continuous_const).intervalIntegrable _ _
  have hBayesUpper := intervalIntegral.integral_mono_on horder hfi hgi (fun θ hθ =>
    mul_le_mul_of_nonneg_left (hBound θ hθ) (sq_nonneg _))
  rw [intervalIntegral.integral_mul_const, Score.integral_priorAmplitude_sq ha, one_mul] at hBayesUpper
  have hBayesLower := L.bayesRisk_lower ha U hU hInfo e
  rw [L.localizedBayesRisk_eq_weighted] at hBayesLower
  have hlower := hBayesLower.trans hBayesUpper
  change _ ≤ worstLoss Q d
  apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + ρ))).2
  change (U + Real.pi ^ 2 / a ^ 2)⁻¹ - (1 + ρ⁻¹) / ↑n ≤ _
  dsimp [bound] at hlower
  linarith only [hlower]

end Paper
