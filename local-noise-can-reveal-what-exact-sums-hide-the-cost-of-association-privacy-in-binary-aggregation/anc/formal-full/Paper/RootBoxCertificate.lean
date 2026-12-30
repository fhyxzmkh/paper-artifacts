import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

namespace Paper

open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem eq_zero_of_norm_le_mul {q : ℝ} (hq : q < 1) {x : E}
    (h : ‖x‖ ≤ q*‖x‖) : x = 0 := by
  apply norm_eq_zero.mp
  by_contra hne
  have hpos := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)
  exact (mul_lt_of_lt_one_left hpos hq).not_ge h

theorem injective_of_small_right_residual [FiniteDimensional ℝ E]
    (B J : E →L[ℝ] E) {q : ℝ≥0} (hq : q < 1)
    (hresidual : ‖ContinuousLinearMap.id ℝ E-B.comp J‖₊ ≤ q) :
    Function.Injective B := by
  let C : E →ₗ[ℝ] E := B.toLinearMap.comp J.toLinearMap
  have hC : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have he := (ContinuousLinearMap.id ℝ E-B.comp J).le_of_opNorm_le
      (show ‖ContinuousLinearMap.id ℝ E-B.comp J‖ ≤ (q : ℝ) from hresidual) x
    change ‖x-C x‖ ≤ (q : ℝ)*‖x‖ at he
    rw [hx,sub_zero] at he
    exact eq_zero_of_norm_le_mul (show (q : ℝ) < 1 from hq) he
  have hs : Function.Surjective C := LinearMap.injective_iff_surjective.mp hC
  have hB : Function.Surjective B.toLinearMap := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨J x,hx⟩
  exact LinearMap.injective_iff_surjective.mpr hB

private theorem dist_eq_zero_of_dist_le_mul {q x : ℝ} (hq : q < 1) (hx : 0 ≤ x)
    (h : x ≤ q*x) : x = 0 := by
  by_contra hne
  exact (mul_lt_of_lt_one_left (lt_of_le_of_ne hx (Ne.symm hne)) hq).not_ge h

/-- The residual and derivative tests certify a unique zero in the stated
closed norm ball. On a finite real product with the sup norm, this is the
componentwise root box. -/
theorem existsUnique_zero_of_root_box [FiniteDimensional ℝ E]
    (F : E → E) (J : E → E →L[ℝ] E) (B : E →L[ℝ] E) (center : E)
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ≥0} (hq : q < 1)
    (hD : ∀ x ∈ closedBall center a, HasFDerivAt F (J x) x)
    (hJ : ∀ x ∈ closedBall center a, ‖ContinuousLinearMap.id ℝ E-B.comp (J x)‖₊ ≤ q)
    (hres : ‖B (F center)‖+(q : ℝ)*a ≤ a) :
    ∃! x, x ∈ closedBall center a ∧ F x = 0 := by
  let G (x : E) := x-B (F x)
  have hcenter : center ∈ closedBall center a := mem_closedBall_self ha
  have hB := injective_of_small_right_residual B (J center) hq (hJ center hcenter)
  have hLip : LipschitzOnWith q G (closedBall center a) := by
    apply Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => ((hasFDerivAt_id x).sub (B.hasFDerivAt.comp x (hD x hx))).hasFDerivWithinAt)
    · exact hJ
    · exact convex_closedBall _ _
  have hG (x : E) (hx : x ∈ closedBall center a) : G x ∈ closedBall center a := by
    rw [mem_closedBall] at hx ⊢
    have hc : dist (G center) center = ‖B (F center)‖ := by
      rw [dist_eq_norm]
      dsimp [G]
      rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    calc
      _ ≤ dist (G x) (G center)+dist (G center) center := dist_triangle _ _ _
      _ ≤ (q : ℝ)*dist x center+‖B (F center)‖ := by
        rw [hc]
        exact add_le_add_left (hLip.dist_le_mul x (mem_closedBall.mpr hx) center hcenter) _
      _ ≤ a := by
        have hmul := mul_le_mul_of_nonneg_left hx (show 0 ≤ (q : ℝ) from q.2)
        linarith only [hmul,hres]
  have hCont : ContinuousOn (fun x => dist (G x) x) (closedBall center a) := by
    have he : (fun x => dist (G x) x) = (fun x : E => ‖x‖) ∘ (G-id) :=
      funext fun x => dist_eq_norm (G x) x
    rw [he]
    exact continuous_norm.comp_continuousOn (hLip.continuousOn.sub continuousOn_id)
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall center a).exists_isMinOn ⟨center,hcenter⟩ hCont
  have hxFix : G x = x := by
    have h : dist (G x) x ≤ (q : ℝ)*dist (G x) x :=
      (hmin (hG x hx)).trans (hLip.dist_le_mul (G x) (hG x hx) x hx)
    exact dist_eq_zero.mp (dist_eq_zero_of_dist_le_mul (show (q : ℝ) < 1 from hq) dist_nonneg h)
  have hxZero : F x = 0 := by
    apply hB
    rw [map_zero]
    exact sub_eq_self.mp hxFix
  refine ⟨x,⟨hx,hxZero⟩,fun y hy => ?_⟩
  have hyFix : G y = y := by simp [G,hy.2]
  have h := hLip.dist_le_mul y hy.1 x hx
  rw [hyFix,hxFix] at h
  exact dist_eq_zero.mp (dist_eq_zero_of_dist_le_mul (show (q : ℝ) < 1 from hq) dist_nonneg h)

end Paper

