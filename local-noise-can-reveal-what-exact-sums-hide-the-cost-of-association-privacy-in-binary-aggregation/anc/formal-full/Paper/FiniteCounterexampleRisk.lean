import Paper.FiniteCounterexample
import Paper.ScalarRisk
import Paper.ExactBudget

open scoped BigOperators

set_option autoImplicit false

namespace Paper.FiniteCounterexample

open ScalarRisk

private theorem bitCount_ff : bitCount (pair false false) = 0 := by decide +kernel
private theorem bitCount_ft : bitCount (pair false true) = 1 := by decide +kernel
private theorem bitCount_tf : bitCount (pair true false) = 1 := by decide +kernel
private theorem bitCount_tt : bitCount (pair true true) = 2 := by decide +kernel

private theorem scalarMass_zero (k : Fin 3) :
    scalarMass 2 (1/5) 0 k = (![9/25, 12/25, 4/25] : Fin 3 → ℝ) k := by
  fin_cases k <;>
    norm_num [scalarMass, countMass, sum_pair, Fintype.sum_bool, bitCount_ff, bitCount_ft,
      bitCount_tf, bitCount_tt, bitWeight, Fin.prod_univ_two, transition, ScalarRisk.representative]

private theorem scalarMass_two (k : Fin 3) :
    scalarMass 2 (1/5) 2 k = (![4/25, 12/25, 9/25] : Fin 3 → ℝ) k := by
  fin_cases k <;>
    norm_num [scalarMass, countMass, sum_pair, Fintype.sum_bool, bitCount_ff, bitCount_ft,
      bitCount_tf, bitCount_tt, bitWeight, Fin.prod_univ_two, transition, ScalarRisk.representative]

private theorem endpoint_average (d : Fin 3 → ℝ) :
    (3/13 : ℝ) ≤
      (squaredError (scalarMass 2 (1/5)) (scalarTarget 2) d 0 +
        squaredError (scalarMass 2 (1/5)) (scalarTarget 2) d 2) / 2 := by
  unfold squaredError
  simp only [scalarMass_zero, scalarMass_two, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    scalarTarget]
  norm_num
  nlinarith [sq_nonneg (d 0 - 4/13), sq_nonneg (d 1 - 1/2), sq_nonneg (d 2 - 9/13)]

private def allZero : Matrix 2 2 := fun _ _ => false
private def allOne : Matrix 2 2 := fun _ _ => true

/-- The equal prior on zero and two input positives gives the stated scalar lower bound. -/
theorem coordinateRule_priorLower (d : Fin 3 → ℝ) (t : Fin 2) :
    (3/13 : ℝ) ≤
      (loss channel allZero t (fun k => d (k t)) +
        loss channel allOne t (fun k => d (k t))) / 2 := by
  have hz : counts allZero t = 0 := by fin_cases t <;> decide +kernel
  have ho : counts allOne t = 2 := by fin_cases t <;> decide +kernel
  rw [column_loss_eq_scalar calibrated, column_loss_eq_scalar calibrated, hz, ho]
  exact endpoint_average d

theorem coordinateRisk_lower : (3/13 : ℝ) ≤ coordinateRisk 2 channel := by
  apply le_ciInf
  intro d
  have hz := loss_le_worstLoss channel (coordinateAsJoint d) allZero (0 : Fin 2)
  have ho := loss_le_worstLoss channel (coordinateAsJoint d) allOne (0 : Fin 2)
  have hp := coordinateRule_priorLower (d 0) 0
  change _ ≤ worstLoss channel (coordinateAsJoint d)
  change loss channel allZero 0 (fun k => d 0 (k 0)) ≤ _ at hz
  change loss channel allOne 0 (fun k => d 0 (k 0)) ≤ _ at ho
  linarith

private def decoderTable : Fin 3 → Fin 3 → ℤ :=
  ![![520, 299, 144], ![581, 469, 419], ![642, 699, 761]]

/-- In the second coordinate the table is transposed, as in Appendix C.3. -/
def decoderNumerator (t : Fin 2) (k : Counts 2 2) : ℤ :=
  if t = 0 then decoderTable (k 0) (k 1) else decoderTable (k 1) (k 0)

noncomputable def decoder : JointDecoder 2 2 :=
  fun t k => (decoderNumerator t k : ℝ) / 1000

/-- Squared loss numerator with common denominator 160000·2000². -/
def lossNumerator (x : Matrix 2 2) (t : Fin 2) : ℤ :=
  ∑ k, releaseNumerator x k * (2 * decoderNumerator t k - 1000 * (countPos x t : ℤ))^2

private theorem decoder_loss_eq (x : Matrix 2 2) (t : Fin 2) :
    loss channel x t (decoder t) = (lossNumerator x t : ℝ) / 640000000000 := by
  unfold loss expect lossNumerator
  simp_rw [release_eq, decoder, fractionPos]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem decoder_cap : ∀ x : Matrix 2 2, ∀ t : Fin 2,
    lossNumerator x t ≤ 144992124928 := by decide +kernel

private def decoderWorstMatrix : Matrix 2 2 := pair (pair true false) (pair true false)

theorem decoder_worstLoss : worstLoss channel decoder = 8849617/39062500 := by
  apply le_antisymm
  · apply worstLoss_le
    intro t x
    rw [decoder_loss_eq]
    have hb : (lossNumerator x t : ℝ) ≤ 144992124928 := by exact_mod_cast decoder_cap x t
    linarith
  · have hn : lossNumerator decoderWorstMatrix 0 = 144992124928 := by decide +kernel
    have hb := loss_le_worstLoss channel decoder decoderWorstMatrix 0
    rw [decoder_loss_eq, hn] at hb
    norm_num at hb
    exact hb

theorem strict_joint_advantage : jointRisk 2 channel < coordinateRisk 2 channel := by
  have hj : jointRisk 2 channel ≤ worstLoss channel decoder :=
    ciInf_le (worstLoss_range_bddBelow channel (id : JointDecoder 2 2 → JointDecoder 2 2)) decoder
  rw [decoder_worstLoss] at hj
  exact hj.trans_lt ((by norm_num : (8849617/39062500 : ℝ) < 3/13).trans_le coordinateRisk_lower)

noncomputable def averagedMask : MaskLaw 2 :=
  productMask (fun _ => 1/5) (fun _ => by norm_num)

theorem averagedMask_weight (u : Row 2) :
    averagedMask.weight u = (∑ x, channel.weight x (maskWith x u)) / 4 := by
  rw [← pair_eta u, sum_pair]
  cases u 0 <;> cases u 1 <;> norm_num [averagedMask, productMask, truthProb, Fin.prod_univ_two,
    channel, numerator, integerSign, maskWith, Fintype.sum_bool]

theorem averagedMask_leakage : D averagedMask.channel 2 = 0 :=
  D_eq_zero_of_independentResponse (productMask_independentResponse (fun _ => 1/5) (fun _ => by norm_num))

end Paper.FiniteCounterexample
