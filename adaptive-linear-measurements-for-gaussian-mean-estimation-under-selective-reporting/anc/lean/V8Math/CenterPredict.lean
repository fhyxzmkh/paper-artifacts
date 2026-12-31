import V8Math.CenterAlt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P : Measure ℝ} {τ u η : ℝ}
    {B : J → Option I → ℝ} {ψ : (J → ℝ) → ℝ}

def centerLoad (B : J → Option I → ℝ) (τ : ℝ) := τ*leftoverSd B none

def centerPredict (B : J → Option I → ℝ) (τ u : ℝ) (ψ : (J → ℝ) → ℝ) (z : J → ℝ) :=
  (ψ z-τ*rowRead (readColumn B none) z)/(u+centerLoad B τ)

omit [Fintype I] in
theorem centerPredict_meas (B : J → Option I → ℝ) (τ u : ℝ) (mψ : Measurable ψ) :
    Measurable (centerPredict B τ u ψ) :=
  (mψ.sub ((rowRead_meas _).const_mul _)).div_const _

omit [Fintype I] in
theorem centerLoad_nonneg (B : J → Option I → ℝ) (ht : 0 ≤ τ) :
    0 ≤ centerLoad B τ := mul_nonneg ht (Real.sqrt_nonneg _)

theorem centerPredict_lp [IsProbabilityMeasure P] (h : CenterAlt P u η)
    (B : J → Option I → ℝ) (τ : ℝ) (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    MemLp (fun p => centerPredict B τ u ψ (projectRows B p)) 2 (centerInput I P) := by
  have hf : MemLp (fun p => ψ (projectRows B p)) 2 (centerInput I P) :=
    MemLp.of_bound (mψ.comp (projectRows_meas B)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => abs_le.mpr (bψ _))
  have hg : MemLp (fun p => rowRead (readColumn B none) (projectRows B p)) 2
      (centerInput I P) := by
    unfold rowRead
    exact memLp_finsetSum _ (fun i _ => (h.axis_lp (B i)).const_mul _)
  simp only [centerPredict,div_eq_inv_mul]
  exact (hf.sub (hg.const_mul _)).const_mul _

theorem center_loss_identity (hv : leverage B none < 1) (ht : 0 ≤ τ) (hu : 0 < u)
    (ψ : (J → ℝ) → ℝ) (s : ℝ) (p : (I → ℝ) × ℝ) :
    (u+centerLoad B τ)*centerPredict B τ u ψ (projectRows B p)-
      (s*u+centerLoad B τ*centerAux B p) =
    ψ (projectRows B p)-(s*u+τ*p.2) := by
  have hc := coordinate_recovery hv (appendReal p.1 p.2)
  change rowRead (readColumn B none) (projectRows B p)+leftoverSd B none*centerAux B p = p.2 at hc
  rw [centerPredict,mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg hu
    (centerLoad_nonneg B ht)).ne',centerLoad]
  linear_combination -τ*hc

end
end V8.RealModel
