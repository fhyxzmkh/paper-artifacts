import V8Math.CenterFloor
import V8Math.FixedPairRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {m : ℕ} {τ u η : ℝ}
  {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def latentRisk (P : Measure ℝ) (τ a : ℝ) (f : (I → ℝ) → ℝ) :=
  ∫ p, (f (centerObserve τ p)-(a+τ*p.2))^2 ∂centerInput I P

theorem centerRisk_transfer {J : Type} {A : Fin m → I → ℝ}
    {B : J → Option I → ℝ} {δ : (Fin m → ℝ) → ℝ} {ψ : (J → ℝ) → ℝ}
    (ha : fixedOutput (centerRows τ A) δ = fixedOutput B ψ) (P : Measure ℝ) (u : ℝ) :
    centerRisk B τ u ψ P = latentRisk P τ u (fixedOutput A δ) := by
  have he (p : (I → ℝ) × ℝ) : ψ (projectRows B p) = fixedOutput A δ (centerObserve τ p) := by
    change fixedOutput B ψ (appendReal p.1 p.2) = δ (observeRows A _)
    rw [← ha,← centerRows_read]
    rfl
  unfold centerRisk latentRisk
  simp_rw [he]

theorem center_fixed_bound (ht : 0 < τ) (hu : 0 < u) (hη : 0 ≤ η)
    (hc : 0 < centerC m u τ η) (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (A : Fin m → I → ℝ) {δ : (Fin m → ℝ) → ℝ} (mδ : Measurable δ)
    (bδ : ∀ z, δ z ∈ Icc (-1:ℝ) 1) :
    u^2*centerFloor (Fintype.card I) m u τ η ≤
      (latentRisk P τ u (fixedOutput A δ)+latentRisk Q τ (-u) (fixedOutput A δ))/2 := by
  obtain ⟨k,hk,B,ho,hs⟩ := exists_ortho_rows (centerRows τ A)
  obtain ⟨ψ,hψ,bψ,hδ⟩ := fixedOutput_transfer hs mδ bδ
  have hx := CenterSpace.of_span hs
  have hm : Fintype.card (Fin k) ≤ m := by simpa only [Fintype.card_fin] using hk
  rw [← centerRisk_transfer hδ P,← centerRisk_transfer hδ Q]
  exact (center_floor_cost hx ho hm ht hu hη hc).trans
    (center_observed_bound ho (hx.available ho) ht.le hu hη hp hq hψ bψ)

end
end V8.RealModel
