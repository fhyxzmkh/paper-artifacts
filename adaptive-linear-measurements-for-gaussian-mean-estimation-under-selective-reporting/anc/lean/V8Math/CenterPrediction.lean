import V8Math.CenterPredict

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P Q : Measure ℝ} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {τ u η : ℝ} {B : J → Option I → ℝ} {ψ g : (J → ℝ) → ℝ}

def centerRisk (B : J → Option I → ℝ) (τ a : ℝ) (ψ : (J → ℝ) → ℝ) (P : Measure ℝ) :=
  ∫ p, (ψ (projectRows B p)-(a+τ*p.2))^2 ∂centerInput I P

def signCredit (B : J → Option I → ℝ) (s : ℝ) (g : (J → ℝ) → ℝ) (P : Measure ℝ) :=
  ∫ p, dualPay s (g (projectRows B p)) ∂centerInput I P

theorem center_sign_bound (ho : OrthoRows B) (hη : 0 ≤ η)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (mg : Measurable g)
    (hl : MemLp (fun x => g (projectRows B x)) 2 (centerInput I P))
    (hr : MemLp (fun x => g (projectRows B x)) 2 (centerInput I Q)) :
    (signCredit B 1 g P+signCredit B (-1) g Q)/2 ≤ sampleTrace B*η :=
  sign_dual_test (mul_nonneg (sampleTrace_nonneg B) hη) (projectRows_meas B)
    (center_projection_kl ho hp.entropy hp.mean) (center_projection_kl ho hq.entropy hq.mean) mg hl hr

theorem center_aux_bound (ho : OrthoRows B) (hv : leverage B none < 1) (hη : 0 ≤ η)
    (hp : CenterAlt P u η) (mg : Measurable g)
    (hl : MemLp (fun x => g (projectRows B x)) 2 (centerInput I P)) :
    (∫ p, dualPay (centerAux B p) (g (projectRows B p)) ∂centerInput I P) ≤ Fintype.card J*η :=
  gauss_dual_test (by positivity) (projectRows_meas B) (centerAux_meas B)
    (center_joint_kl ho hv hp.entropy hp.mean) mg hl (hp.axis_lp _)

theorem center_single_lower (ho : OrthoRows B) (hv : leverage B none < 1)
    (ht : 0 ≤ τ) (hu : 0 < u) (hη : 0 ≤ η) (hp : CenterAlt P u η)
    (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) {s : ℝ} (hs : s^2 = 1) :
    u^2+centerLoad B τ^2*(1-u^2)-2*(u+centerLoad B τ)*
      (u*signCredit B s (centerPredict B τ u ψ) P+centerLoad B τ*(Fintype.card J*η)) ≤
      centerRisk B τ (s*u) ψ P := by
  have hh : 1-u^2 ≤ ∫ p, centerAux B p^2 ∂centerInput I P := by
    have he := hp.axis_second (residualRow B none) (residualRow_norm ho hv)
    unfold centerAux
    unfold centerAxis at he
    rw [he]
    linarith only [mul_nonneg (sq_nonneg (residualRow B none none)) (sq_nonneg u)]
  have hl := centerPredict_lp hp B τ mψ bψ
  have ha := center_aux_bound ho hv hη hp (centerPredict_meas B τ u mψ) hl
  have hx := dual_loss_lower hl (show MemLp (centerAux B) 2 (centerInput I P) from hp.axis_lp _)
    (hp.axis_mean _) hs hu.le (centerLoad_nonneg B ht) hh ha
  simp_rw [center_loss_identity hv ht hu] at hx
  exact hx

end
end V8.RealModel
