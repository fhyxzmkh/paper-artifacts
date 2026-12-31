import V8Math.MillCommon

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ u : ℝ}

theorem mill_split (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (hu : 0 < u) :
    millV B u τ • residualRow B none =
      centerW (Fintype.card I) u τ • millAxis0 I τ + millL B u τ • millAxis1 B u τ := by
  have hm : millL B u τ • millAxis1 B u τ = millRemainder B u τ := by
    by_cases hl : millL B u τ = 0
    · have he : millRemainder B u τ = 0 := by
        by_contra hh
        have hp := rowRead_pos hh
        rw [millRemainder_norm hs ho ht hu,hl] at hp
        norm_num at hp
      rw [hl,zero_smul,he]
    rw [millAxis1,smul_smul,mul_inv_cancel₀ hl,one_smul]
  rw [hm,millRemainder,add_comm,sub_add_cancel]

theorem millAxis1_silent (hs : CenterSpace τ B) (ho : OrthoRows B) (u : ℝ) (j : J) :
    rowRead (B j) (millAxis1 B u τ) = 0 := by
  rw [millAxis1,rowRead_snd_scale,millRemainder,rowRead_snd_sub,rowRead_snd_scale,
    rowRead_snd_scale,millAxis0_silent hs,rowRead_symm (B j),residualRow,rowRead_scale,
    leftover_orthogonal ho,mul_zero,mul_zero,mul_zero,sub_zero,mul_zero]

theorem millAxis1_cross (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (u : ℝ) :
    rowRead (millAxis1 B u τ) (millAxis0 I τ) = 0 := by
  rw [millAxis1,rowRead_scale,millRemainder_zero hs ho ht,mul_zero]

theorem millAxis1_norm (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hl : millL B u τ ≠ 0) :
    rowRead (millAxis1 B u τ) (millAxis1 B u τ) = 1 := by
  rw [millAxis1,rowRead_scale,rowRead_snd_scale,millRemainder_norm hs ho ht hu,
    ← mul_assoc,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hl)]

theorem millAxis0_last (I : Type) [Fintype I] (ht : 0 < τ) (hu : 0 < u) :
    millAxis0 I τ none = centerW (Fintype.card I) u τ * (u/τ) := by
  rw [millAxis0,Pi.smul_apply,smul_eq_mul,centerW_eq _ ht]
  change (√(1+Fintype.card I*τ^2))⁻¹*1 = _
  field_simp

theorem millAxis1_last (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hl : millL B u τ ≠ 0) :
    millAxis1 B u τ none = millL B u τ * (u/τ) := by
  have hx : residualRow B none none = millV B u τ*(u/τ) := by
    rw [center_aux_coeff (hs.available ho),millV,centerLoad]
    field_simp
  have he := congrFun (mill_split hs ho ht hu) none
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,hx,millAxis0_last I ht hu] at he
  apply mul_left_cancel₀ hl
  rw [← mul_assoc,← sq,millL_sq hs ho ht hu]
  linarith only [he]

end
end V8.RealModel
