import V8Math.SignedRiskLaws
import V8Math.SignedFixedProtocol
import V8Math.SignedQuadratic
import V8Math.SignedAbort

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

def signedOmega (a : Fin 4 → ℝ) (d p : ℝ) (z : Fin 4 → ℝ) :=
  signedWeight d p (rowRead a z)

def signedPilotResidual {n : ℕ} (x : Fin n → ℝ) := signedAverage (fun y : ℝ => y) x

def signedCenteredIdeal {n k : ℕ} (a v : Fin 4 → ℝ) (d p y : ℝ) (z : SignedInputs n k) :=
  let ν := signedPilotResidual z.1
  ν+(capBiasUnit*y/k)*(∑ j, signedOmega a d p (z.2 j)*(rowRead v (z.2 j)-√d*ν))

def signedAbort {k : ℕ} (z : Fin k → Fin 4 → ℝ) : Prop :=
  (∑ j, signedAdaptiveWeightSq (z j)) < 213

theorem signed_pilot_residual_eq {n k : ℕ} (hn : 0 < n) (μ : ℝ) (x : SignedSite n k → ℝ) :
    signedPilotResidual (signedInputs μ x).1 = signedSamplePilot x-μ := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [signedPilotResidual,signedInputs,signedAverage,signedSamplePilot,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem signed_row_shift {κ : Type} [Fintype κ] (a z : κ → ℝ) (μ : ℝ) :
    rowRead a (fun i => z i-μ) = rowRead a z-μ*(∑ i, a i) := by
  simp_rw [rowRead,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_comm]

theorem signed_centered_ideal_eq {n k : ℕ} (hn : 0 < n) (μ : ℝ) (x : SignedSite n k → ℝ)
    (a v : Fin 4 → ℝ) (d p y : ℝ) (ha : (∑ i, a i) = 0) (hv : (∑ i, v i) = √d) :
    signedCenteredIdeal a v d p y (signedInputs μ x) = signedIdealWith a v d p y x-μ := by
  simp only [signedCenteredIdeal,signed_pilot_residual_eq hn,signedIdealWith]
  have heD (j : Fin k) : rowRead a ((signedInputs μ x).2 j) = rowRead a (fun i => x (.inr (j,i))) := by
    unfold signedInputs
    rw [signed_row_shift,ha,mul_zero,sub_zero]
  have heU (j : Fin k) :
      rowRead v ((signedInputs μ x).2 j)-√d*(signedSamplePilot x-μ) =
        rowRead v (fun i => x (.inr (j,i)))-√d*signedSamplePilot x := by
    change rowRead v (fun i => x (.inr (j,i))-μ)-√d*(signedSamplePilot x-μ) = _
    rw [signed_row_shift,hv]
    ring
  simp_rw [signedOmega,heD,heU]
  ring

theorem signed_abort_eq {n k : ℕ} (μ : ℝ) (x : SignedSite n k → ℝ) :
    signedAbort (signedInputs μ x).2 ↔ signedWeightEnergy (signedGroupContrast x) < 213 := by
  have he (j : Fin k) : rowRead signedContrast4 ((signedInputs μ x).2 j) = signedGroupContrast x j := by
    change rowRead signedContrast4 (fun i => x (.inr (j,i))-μ) = _
    rw [signed_row_shift,signedContrast4_sum,mul_zero,sub_zero]
    rfl
  simp only [signedAbort,signedAdaptiveWeightSq,he,signedWeightEnergy]

theorem signed_omega_meas (a : Fin 4 → ℝ) (d p : ℝ) : Measurable (signedOmega a d p) :=
  (signedWeight_meas d p).comp (rowRead_meas a)

theorem signed_centered_total_meas (a v : Fin 4 → ℝ) (d p ε : ℝ) (h : ℝ → ℝ) :
    Measurable (signedCenteredTotal a v d p ε h) :=
  ((rowRead_meas v).sub_const _).mul (signed_omega_meas a d p)

theorem signed_centered_ideal_meas (n k : ℕ) (a v : Fin 4 → ℝ) (d p y : ℝ) :
    Measurable (signedCenteredIdeal (n := n) (k := k) a v d p y) := by
  have mν : Measurable (fun z : SignedInputs n k => signedPilotResidual z.1) :=
    (signed_average_meas measurable_id).comp measurable_fst
  unfold signedCenteredIdeal
  apply mν.add
  apply Measurable.const_mul _ _
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable (fun z : SignedInputs n k => z.2 j) := (measurable_pi_apply j).comp measurable_snd
  exact ((signed_omega_meas a d p).comp hj).mul (((rowRead_meas v).comp hj).sub (mν.const_mul _))

theorem signed_abort_meas (k : ℕ) : MeasurableSet {z : Fin k → Fin 4 → ℝ | signedAbort z} := by
  unfold signedAbort
  exact measurableSet_lt (Finset.measurable_sum _ fun j _ =>
    ((signed_omega_meas signedContrast4 2 0.497).comp (measurable_pi_apply j)).pow_const _) measurable_const

theorem signed_pilot_residual_neg {n : ℕ} (x : Fin n → ℝ) :
    signedPilotResidual (-x) = -signedPilotResidual x := by
  simp only [signedPilotResidual,signedAverage,Pi.neg_apply,Finset.sum_neg_distrib,neg_div]

theorem signed_centered_ideal_neg {n k : ℕ} (a v : Fin 4 → ℝ) (d p y : ℝ) (z : SignedInputs n k) :
    signedCenteredIdeal a v d p y (-z) = -signedCenteredIdeal a v d p y z := by
  have h (r : Fin 4 → ℝ) (i : Fin 4 → ℝ) : rowRead r (-i) = -rowRead r i := by
    simp [rowRead,Finset.sum_neg_distrib]
  simp only [signedCenteredIdeal,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,signed_pilot_residual_neg,
    h,signedOmega,signed_weight_even,mul_neg,neg_sub_neg]
  have hg (j : Fin k) :
      signedWeight d p (rowRead a (z.2 j)) * (√d*signedPilotResidual z.1-rowRead v (z.2 j)) =
        -(signedWeight d p (rowRead a (z.2 j)) * (rowRead v (z.2 j)-√d*signedPilotResidual z.1)) := by ring
  simp_rw [hg,Finset.sum_neg_distrib]
  ring

theorem signed_abort_neg {k : ℕ} (z : Fin k → Fin 4 → ℝ) :
    signedAbort (-z) ↔ signedAbort z := by
  have h (r : Fin 4 → ℝ) (i : Fin 4 → ℝ) : rowRead r (-i) = -rowRead r i := by
    simp [rowRead,Finset.sum_neg_distrib]
  simp only [signedAbort,signedAdaptiveWeightSq,Pi.neg_apply,h,signed_weight_even]

end
end V8.RealModel
