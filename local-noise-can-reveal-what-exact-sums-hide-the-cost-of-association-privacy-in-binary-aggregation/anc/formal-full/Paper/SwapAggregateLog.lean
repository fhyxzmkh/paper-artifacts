import Paper.SwapLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false

open Set

namespace Paper

variable {n T : ℕ}

noncomputable def scaledRowCharacteristic (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) (s : ℝ) : ℂ :=
  rowCharacteristic Q (fun t => s * θ t) x

theorem scaledRowCharacteristic_eq (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) (s : ℝ) :
    scaledRowCharacteristic Q θ x s =
      complexExpectation (Q.weight x) (fun y => phase (s * rowProjection θ y)) := by
  unfold scaledRowCharacteristic rowCharacteristic
  have h (y : Row T) : rowProjection (fun t => s * θ t) y = s * rowProjection θ y := by
    simp only [rowProjection, mul_assoc, ← Finset.mul_sum]
  simp only [h]

@[simp] theorem scaledRowCharacteristic_zero (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) :
    scaledRowCharacteristic Q θ x 0 = 1 := by
  rw [scaledRowCharacteristic_eq]
  simp [complexExpectation, phase, ← Complex.ofReal_sum, Q.mass]

theorem scaledRowCharacteristic_continuous (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) :
    Continuous (scaledRowCharacteristic Q θ x) := by
  have he := funext (scaledRowCharacteristic_eq Q θ x)
  rw [he]
  unfold complexExpectation phase
  fun_prop

theorem scaledRowCharacteristic_re_lower (Q : Channel T) (θ : Fin T → ℝ) (x : Row T) (s : ℝ) :
    1 - (s^2/2) * (∑ y, Q.weight x y * (rowProjection θ y)^2) ≤
      (scaledRowCharacteristic Q θ x s).re := by
  rw [scaledRowCharacteristic_eq]
  exact finiteCharacteristic_re_lower _ _ (Q.nonneg x) (Q.mass x) s

private theorem one_sub_nat_mul_le_pow {c : ℝ} (hc : c ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * c ≤ (1-c)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ ≤ (1 - (n : ℝ) * c) * (1 - c) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg c)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hc)

theorem aggregateCharacteristic_modulus_lower (Q : Channel T) (x : Matrix n T)
    (θ : Fin T → ℝ) (s B : ℝ) (hB : ∀ i, ∑ y, Q.weight (x i) y * (rowProjection θ y)^2 ≤ B)
    (hsmall : s^2 * B / 2 ≤ 1) :
    1 - (n : ℝ) * (s^2 * B / 2) ≤
      ‖aggregateCharacteristic Q (fun t => s * θ t) x‖ := by
  let c := s^2 * B / 2
  have hrow (i : Fin n) : 1 - c ≤ ‖scaledRowCharacteristic Q θ (x i) s‖ := by
    have hp := mul_le_mul_of_nonneg_left (hB i) (by positivity : 0 ≤ s^2 / 2)
    refine (le_trans ?_ (scaledRowCharacteristic_re_lower Q θ (x i) s)).trans (Complex.re_le_norm _)
    unfold c
    linarith
  rw [aggregateCharacteristic_eq_prod, norm_prod]
  refine (one_sub_nat_mul_le_pow hsmall n).trans ?_
  have h (K : Finset (Fin n)) :
      (∏ _ ∈ K, (1 - c)) ≤ ∏ i ∈ K, ‖scaledRowCharacteristic Q θ (x i) s‖ := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert i K hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hrow i) ih (Finset.prod_nonneg fun _ _ => (show 0 ≤ 1 - c from sub_nonneg.mpr hsmall)) (norm_nonneg _)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, scaledRowCharacteristic] using h Finset.univ

noncomputable def aggregateRowLog (Q : Channel T) (θ : Fin T → ℝ) (x : Matrix n T) (s : ℝ) : ℂ :=
  ∑ i, Complex.log (scaledRowCharacteristic Q θ (x i) s)

theorem aggregateRowLog_continuousOn (Q : Channel T) (θ : Fin T → ℝ) (x : Matrix n T)
    {S : Set ℝ} (hR : ∀ i (s : ℝ), s ∈ S → 0 < (scaledRowCharacteristic Q θ (x i) s).re) :
    ContinuousOn (aggregateRowLog Q θ x) S := by
  apply continuousOn_finsetSum
  intro i _ s hs
  have hm := Complex.mem_slitPlane_iff.mpr (Or.inl (hR i s hs))
  exact ((Complex.differentiableAt_log hm).continuousAt.comp
    ((scaledRowCharacteristic_continuous Q θ (x i)).continuousAt)).continuousWithinAt

theorem aggregateRowLog_exp (Q : Channel T) (θ : Fin T → ℝ) (x : Matrix n T) (s : ℝ)
    (hR : ∀ i, 0 < (scaledRowCharacteristic Q θ (x i) s).re) :
    Complex.exp (aggregateRowLog Q θ x s) = aggregateCharacteristic Q (fun t => s * θ t) x := by
  rw [aggregateRowLog, Complex.exp_sum, aggregateCharacteristic_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact Complex.exp_log (fun h => by
    have hh := hR i
    rw [h, Complex.zero_re] at hh
    exact lt_irrefl _ hh)

theorem aggregateRowLog_sameTotals (Q : Channel T) (θ : Fin T → ℝ) (x y : Matrix n T)
    (he : counts x = counts y) {S : ℝ} (hD : D Q n ≤ 1/8)
    (hx : ∀ i (s : ℝ), s ∈ Icc 0 S → 0 < (scaledRowCharacteristic Q θ (x i) s).re)
    (hy : ∀ i (s : ℝ), s ∈ Icc 0 S → 0 < (scaledRowCharacteristic Q θ (y i) s).re)
    (hY : ∀ s ∈ Icc 0 S, (1/2 : ℝ) ≤ ‖aggregateCharacteristic Q (fun t => s * θ t) y‖)
    (s : ℝ) (hs : s ∈ Icc 0 S) :
    aggregateRowLog Q θ x s - aggregateRowLog Q θ y s =
      Complex.log (aggregateCharacteristic Q (fun t => s * θ t) x /
        aggregateCharacteristic Q (fun t => s * θ t) y) ∧
    ‖aggregateRowLog Q θ x s - aggregateRowLog Q θ y s‖ ≤ 6 * D Q n := by
  let F (s : ℝ) := aggregateRowLog Q θ x s - aggregateRowLog Q θ y s
  let A (s : ℝ) := aggregateCharacteristic Q (fun t => s * θ t) x
  let B (s : ℝ) := aggregateCharacteristic Q (fun t => s * θ t) y
  have hF := (aggregateRowLog_continuousOn Q θ x hx).sub (aggregateRowLog_continuousOn Q θ y hy)
  have hF₀ : F 0 = 0 := by simp [F, aggregateRowLog]
  have hExp (v : ℝ) (hv : v ∈ Icc 0 S) : Complex.exp (F v) = A v / B v := by
    unfold F
    rw [Complex.exp_sub, aggregateRowLog_exp Q θ x v (fun i => hx i v hv),
      aggregateRowLog_exp Q θ y v (fun i => hy i v hv)]
  have hnear (v : ℝ) (hv : v ∈ Icc 0 S) : ‖Complex.exp (F v) - 1‖ ≤ 4 * D Q n := by
    have hnz : B v ≠ 0 := by
      intro h
      have hh := hY v hv
      change (1/2 : ℝ) ≤ ‖B v‖ at hh
      rw [h, norm_zero] at hh
      norm_num at hh
    rw [hExp v hv, show A v / B v - 1 = (A v - B v) / B v by field_simp, norm_div]
    have ht : ‖A v - B v‖ ≤ 2 * D Q n := aggregateCharacteristic_sameTotals_bound Q _ x y he
    calc
      _ ≤ (2 * D Q n) / ‖B v‖ := div_le_div_of_nonneg_right ht (norm_nonneg _)
      _ ≤ (2 * D Q n) / (1/2) :=
        div_le_div_of_nonneg_left ((norm_nonneg _).trans ht) (by norm_num) (hY v hv)
      _ = _ := by ring
  obtain ⟨h, hb⟩ := continuousLog_near_one hF hF₀ (fun v hv => (hnear v hv).trans (by linarith)) s hs
  change F s = Complex.log (A s / B s) ∧ ‖F s‖ ≤ _
  refine ⟨(hExp s hs ▸ h).symm, ?_⟩
  exact hb.trans ((mul_le_mul_of_nonneg_left (hnear s hs) (by norm_num)).trans_eq (by ring))

end Paper
