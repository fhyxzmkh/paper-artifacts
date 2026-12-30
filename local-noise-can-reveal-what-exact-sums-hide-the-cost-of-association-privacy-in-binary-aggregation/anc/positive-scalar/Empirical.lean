import Paper.SharpBoundedFinite
import Mathlib.Tactic

/- Generalization of the empirical-target transfer in Paper.IrregularScore.
Here the input row may have arbitrary dependence between attributes. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Paper
namespace Comparison
variable {n T : ℕ}

structure Input (t : Fin T) (θ : ℝ) where
  w : Row T → ℝ
  nn : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  mean : ∑ x, w x * sign (x t) = θ

variable {t : Fin T} {θ : ℝ}

def Input.out (a : Input t θ) (Q : Channel T) (y : Row T) :=
  ∑ x, a.w x * Q.weight x y

def raw (a : Input t θ) (x : Paper.Matrix n T) := ∏ i, a.w (x i)
def obs (Q : Channel T) (a : Input t θ) (y : Paper.Matrix n T) :=
  ∏ i, a.out Q (y i)

lemma raw_sum (a : Input t θ) : ∑ x : Paper.Matrix n T, raw a x = 1 := by
  unfold raw
  rw [← Fintype.prod_sum]
  simp only [a.mass,Finset.prod_const_one]

lemma fiber_sign (a : Input t θ) (b : Bool) :
    (∑ x, if x t = b then a.w x else 0) = ScalarRisk.transition θ true b := by
  have e (x : Row T) : (if x t = b then a.w x else 0) =
      (a.w x + sign b * (a.w x * sign (x t)))/2 := by
    cases b <;> cases x t <;> norm_num [sign]
  simp only [e,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,a.mean,a.mass]
  cases b <;> norm_num [sign,ScalarRisk.transition]
  ring


private theorem rawProductMass_sign_fiber (a : Input t θ) (u : ScalarRisk.Bits n) :
    (∑ x : Paper.Matrix n T, if (fun i => x i t) = u then raw a x else 0) =
      signSampleMass n θ u := by
  classical
  let p (i : Fin n) (x : Row T) := if x t = u i then a.w x else 0
  have hpoint (x : Paper.Matrix n T) : (if (fun i => x i t) = u then raw a x else 0) =
      ∏ i, p i (x i) := by
    by_cases h : (fun i => x i t) = u
    · have hi (i : Fin n) : x i t = u i := congrFun h i
      simp [hi, p, raw]
    · rw [ite_eq_right h]
      have hex : ∃ i, x i t ≠ u i := by
        by_contra! hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  simp only [p, fiber_sign, signSampleMass, ScalarRisk.bitWeight]

private theorem rawProductMass_expect_signs (a : Input t θ) (f : ScalarRisk.Bits n → ℝ) :
    ∑ x : Paper.Matrix n T, raw a x * f (fun i => x i t) =
      ∑ u, signSampleMass n θ u * f u := by
  classical
  calc
    _ = ∑ x : Paper.Matrix n T, ∑ u : ScalarRisk.Bits n,
          (if (fun i => x i t) = u then raw a x else 0) * f u := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, rawProductMass_sign_fiber a]

private noncomputable def matrixSignTarget (x : Paper.Matrix n T) (t : Fin T) : ℝ :=
  2 * fractionPos x t - 1

private theorem matrixSignTarget_eq (x : Paper.Matrix n T) (t : Fin T) :
    matrixSignTarget x t = empiricalSignMean (fun i => x i t) := by
  unfold matrixSignTarget empiricalSignMean fractionPos
  change 2 * ((countPos x t : ℝ) / n) - 1 = 2 * (countPos x t : ℝ) / n - 1
  ring

private theorem rawProductMass_target_mse (a : Input t θ) (hn : 0 < n) :
    ∑ x : Paper.Matrix n T, raw a x * (matrixSignTarget x t - θ) ^ 2 =
      (1 - θ ^ 2) / (n : ℝ) := by
  simp only [matrixSignTarget_eq]
  rw [rawProductMass_expect_signs a (fun u => (empiricalSignMean u - θ) ^ 2),
    empiricalSignMean_meanSquared hn θ]

private theorem reportProductMass_eq_sum (Q : Channel T) (a : Input t θ) (y : Paper.Matrix n T) :
    obs Q a y = ∑ x, raw a x * outputWeight Q x y := by
  classical
  unfold obs Input.out raw outputWeight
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

theorem input_bound (Q : Channel T) (a : Input t θ) {ρ : ℝ}
    (hρ : 0 < ρ) (hn : 0 < n)
    (d : JointDecoder n T) :
    (∑ y : Paper.Matrix n T, obs Q a y * (2 * d t (counts y) - 1 - θ) ^ 2) ≤
      4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) / (n : ℝ) := by
  let e := fun y : Paper.Matrix n T => 2 * d t (counts y) - 1
  let M := fun x : Paper.Matrix n T => matrixSignTarget x t
  have hρ₁ : 0 ≤ 1 + ρ := by linarith
  have hρ₂ : 0 ≤ 1 + ρ⁻¹ := by positivity
  have hinner (x : Paper.Matrix n T) : ∑ y, outputWeight Q x y * (e y - θ) ^ 2 ≤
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
    _ = ∑ x : Paper.Matrix n T, raw a x * ∑ y, outputWeight Q x y * (e y - θ) ^ 2 := by
      simp only [reportProductMass_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum, mul_assoc, e]
    _ ≤ ∑ x : Paper.Matrix n T, raw a x *
        (4 * (1 + ρ) * worstLoss Q d + (1 + ρ⁻¹) * (M x - θ) ^ 2) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x)
        (Finset.prod_nonneg (fun j _ => a.nn (x j)))
    _ = (∑ x : Paper.Matrix n T, raw a x) * (4 * (1 + ρ) * worstLoss Q d) +
        (1 + ρ⁻¹) * ∑ x : Paper.Matrix n T, raw a x * (M x - θ) ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      rw [raw_sum, one_mul]
      change 4 * (1 + ρ) * worstLoss Q d +
        (1 + ρ⁻¹) * (∑ x : Paper.Matrix n T, raw a x * (matrixSignTarget x t - θ) ^ 2)
        ≤ _
      rw [rawProductMass_target_mse a hn, ← mul_div_assoc]
      gcongr
      nlinarith only [sq_nonneg θ, hρ₂, mul_nonneg hρ₂ (sq_nonneg θ)]
#print axioms input_bound
end Comparison
