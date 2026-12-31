import V8Math.CenterRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ}

def sampleTrace (B : J → Option I → ℝ) := ∑ i, leverage B (some i)

theorem sampleTrace_nonneg (B : J → Option I → ℝ) : 0 ≤ sampleTrace B := by
  unfold sampleTrace leverage
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem center_observed_trace (ho : OrthoRows B) :
    sampleTrace B = Fintype.card J - leverage B none := by
  have ht := leverage_trace ho
  rw [Fintype.sum_option] at ht
  unfold sampleTrace
  linarith

omit [Fintype I] in
theorem center_sd_square (hv : leverage B none < 1) :
    leftoverSd B none ^2 = 1-leverage B none :=
  Real.sq_sqrt (sub_nonneg.mpr hv.le)

omit [Fintype I] in
theorem center_aux_coeff (hv : leverage B none < 1) :
    residualRow B none none = leftoverSd B none := by
  have he : leftoverRow B none none = 1-leverage B none := by
    classical
    simp [leftoverRow,rowMix,readColumn,leverage,unitRow,sq]
  rw [residualRow,Pi.smul_apply,smul_eq_mul,he,← center_sd_square hv]
  have hp := leftoverSd_pos hv
  field_simp

omit [Fintype I] in
theorem center_joint_leverage (hv : leverage B none < 1) :
    leverage (augmentedRows B none) none = 1 := by
  rw [leverage,Fintype.sum_option]
  change residualRow B none none ^2+leverage B none = 1
  rw [center_aux_coeff hv,center_sd_square hv]
  ring

theorem center_joint_trace (ho : OrthoRows B) (hv : leverage B none < 1) :
    sampleTrace (augmentedRows B none) = (Fintype.card J:ℝ) := by
  rw [center_observed_trace (augmentedRows_ortho ho hv),center_joint_leverage hv,
    Fintype.card_option,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem CenterSpace.sd_lower {τ : ℝ} (h : CenterSpace τ B) (ho : OrthoRows B) :
    1/√(1+Fintype.card I*τ^2) ≤ leftoverSd B none := by
  have hp := leftoverSd_pos (h.available ho)
  have ht : 0 < 1+Fintype.card I*τ^2 := by positivity
  apply le_of_sq_le_sq _ hp.le
  rw [div_pow,one_pow,Real.sq_sqrt ht.le,center_sd_square (h.available ho),div_le_iff₀ ht]
  exact h.cost ho

end
end V8.RealModel
