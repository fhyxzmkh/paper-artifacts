import SparseMoments
import Paper.DirectInversion
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Preprint.Triple
open Paper Sprint
variable {m : ℕ} (q : MaskLaw (m*3))

theorem uniformOnSupport (y : Row (m*3)) (hy : uniformAverage (processed q) y ≠ 0) :
    uniformAverage (processed q) y = 1 / (6:ℝ)^m := by
  rw [productLaw] at hy ⊢
  have h (i : Fin m) : prob (blocks m y i) = (1:ℝ)/6 := by
    have hn : prob (blocks m y i) ≠ 0 := fun e => hy (Finset.prod_eq_zero (Finset.mem_univ i) e)
    unfold prob allowed at *
    split <;> simp_all
  simp [h]

theorem sparseSupport :
    let U := (Finset.univ.filter fun y => uniformAverage (processed q) y ≠ 0)
    (U.card : ℝ) / Fintype.card (Row (m*3)) = (3/4:ℝ)^m ∧
    densityL2 (processed q) ^ 2 = (4/3:ℝ)^m := by
  classical
  let P := uniformAverage (processed q)
  have hm : ∑ y, P y = 1 := by
    unfold P
    simp_rw [productLaw]
    rw [factor (fun _ => prob)]
    simp [probSum]
  have hc : Fintype.card (Row (m*3)) = 8^m := by
    rw [Fintype.card_congr (blocks m), Fintype.card_fun]
    simp [X]
  let U := Finset.univ.filter fun y => P y ≠ 0
  have hs : (U.card:ℝ) * (1 / (6:ℝ)^m) = 1 := by
    apply Eq.trans _ hm
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : P y = 0
    · simp [h]
    · exact (ite_eq_left h).trans (uniformOnSupport q y h).symm
  have hu : (U.card:ℝ) = (6:ℝ)^m := by
    field_simp at hs
    exact hs
  constructor
  · change (U.card:ℝ)/_ = _
    rw [hc,hu]
    push_cast
    rw [← div_pow]
    norm_num
  · unfold densityL2
    rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))]
    have e (y : Row (m*3)) :
        uniformOutputDensity (processed q) y ^ 2 = ((8:ℝ)^m)^2 / 6^m * P y := by
      unfold uniformOutputDensity
      rw [hc]
      push_cast
      change ((8:ℝ)^m * P y)^2 = _
      by_cases h : P y = 0
      · simp [h]
      · have h' : P y = 1/(6:ℝ)^m := uniformOnSupport q y h
        rw [h']
        ring
    simp_rw [e]
    rw [← Finset.mul_sum,hm,hc]
    push_cast
    rw [show (4/3:ℝ) = 8/6 by norm_num,div_pow]
    field_simp

theorem risk [Nonempty (Fin (m*3))] {n : ℕ} (hn : 0 < n) {g : ℝ} (hg : 0 < g)
    (hc : Calibrated q.channel (fun _ => g)) :
    worstLoss (processed q) (coordinateAsJoint (fun _ => ScalarRisk.invertGain n (g/9))) =
      (81-g^2)/(4*(n:ℝ)*g^2) := by
  rw [invertGain_worstLoss_uniform _ hn (by positivity) (postGain q hc)]
  have h : 0 < (n:ℝ) := by positivity
  field_simp
  ring
end Preprint.Triple
