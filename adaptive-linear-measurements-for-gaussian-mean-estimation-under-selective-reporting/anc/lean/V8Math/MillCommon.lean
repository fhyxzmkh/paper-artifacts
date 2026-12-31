import V8Math.MillSimpleNumeric
import V8Math.NormalizeAxis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ u : ℝ}

def millAxis0 (I : Type) [Fintype I] (τ : ℝ) :=
  (√(1+Fintype.card I*τ^2))⁻¹ • centerProbe I τ

def millL (B : J → Option I → ℝ) (u τ : ℝ) :=
  √(millV B u τ^2-centerW (Fintype.card I) u τ^2)

def millRemainder (B : J → Option I → ℝ) (u τ : ℝ) :=
  millV B u τ • residualRow B none - centerW (Fintype.card I) u τ • millAxis0 I τ

def millAxis1 (B : J → Option I → ℝ) (u τ : ℝ) :=
  (millL B u τ)⁻¹ • millRemainder B u τ

theorem millAxis0_norm (I : Type) [Fintype I] (τ : ℝ) :
    rowRead (millAxis0 I τ) (millAxis0 I τ) = 1 := by
  have h : 0 < 1+Fintype.card I*τ^2 := by positivity
  rw [millAxis0,rowRead_scale,rowRead_snd_scale,centerProbe_norm,← mul_assoc,← sq,
    inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

omit [Fintype J] in
theorem millAxis0_silent (hs : CenterSpace τ B) (j : J) :
    rowRead (B j) (millAxis0 I τ) = 0 := by
  rw [millAxis0,rowRead_snd_scale,hs j,mul_zero]

theorem millAxis0_dot (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (u : ℝ) :
    millV B u τ * rowRead (residualRow B none) (millAxis0 I τ) =
      centerW (Fintype.card I) u τ := by
  have h := leftoverSd_pos (hs.available ho)
  rw [millV,centerLoad,residualRow,rowRead_scale,millAxis0,rowRead_snd_scale,
    hs.residual,centerW_eq _ ht]
  simp only [div_eq_mul_inv]
  rw [show τ * leftoverSd B none * u⁻¹ * ((leftoverSd B none)⁻¹ *
      ((√(1+Fintype.card I*τ^2))⁻¹ * 1)) =
      τ * (√(1+Fintype.card I*τ^2))⁻¹ * u⁻¹ * (leftoverSd B none * (leftoverSd B none)⁻¹)
      by ring,mul_inv_cancel₀ h.ne',mul_one]

theorem millL_sq (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (hu : 0 < u) :
    millL B u τ^2 = millV B u τ^2-centerW (Fintype.card I) u τ^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (centerW_nonneg _ hu _) (centerW_le hs ho ht hu) 2))

theorem millRemainder_zero (hs : CenterSpace τ B) (ho : OrthoRows B) (ht : 0 < τ) (u : ℝ) :
    rowRead (millRemainder B u τ) (millAxis0 I τ) = 0 := by
  rw [millRemainder,rowRead_sub,rowRead_scale,rowRead_scale,millAxis0_dot hs ho ht,
    millAxis0_norm,mul_one,sub_self]

theorem millRemainder_norm (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) :
    rowRead (millRemainder B u τ) (millRemainder B u τ) = millL B u τ^2 := by
  have h := millAxis0_dot hs ho ht u
  rw [millL_sq hs ho ht hu,millRemainder,rowRead_sub,rowRead_scale,rowRead_scale,rowRead_snd_sub,
    rowRead_snd_sub,rowRead_snd_scale,rowRead_snd_scale,rowRead_snd_scale,rowRead_snd_scale,
    residualRow_norm ho (hs.available ho),millAxis0_norm,rowRead_symm (millAxis0 I τ)]
  linarith only [congrArg (fun x => centerW (Fintype.card I) u τ*x) h]

end
end V8.RealModel
