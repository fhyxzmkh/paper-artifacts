import V8Math.ProxyIndep
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel
noncomputable section


private theorem projected_block_preserving {I : Type} [Fintype I]
    (S : I → Prop) [DecidablePred S] {P : Measure ℝ} [IsProbabilityMeasure P] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) S)
      (repetitions I P) ((repetitions {i // S i} P).prod (repetitions {i // ¬ S i} P)) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : I => P) S

/-- In a product law, integrate a single report first by replacing only its coordinate. -/
theorem projected_integral_update {n : ℕ}
    {P : Measure ℝ} [IsProbabilityMeasure P] (i : Fin (n+1)) {G : (Fin (n+1) → ℝ) → ℝ}
    (hG : Integrable G (repetitions (Fin (n+1)) P)) :
    (∫ x, G x ∂repetitions (Fin (n+1)) P) =
      ∫ x, (∫ u, G (Function.update x i u) ∂P) ∂repetitions (Fin (n+1)) P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let R := repetitions (Fin n) P
  have he : MeasurePreserving e (repetitions (Fin (n+1)) P) (P.prod R) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i
  have hU (x : Fin (n+1) → ℝ) (u : ℝ) : e.symm (u,(e x).2) = Function.update x i u := by
    change i.insertNth u (i.removeNth x) = Function.update x i u
    exact i.insertNth_removeNth u x
  let A (y : ℝ × (Fin n → ℝ)) := G (e.symm y)
  let L (z : Fin n → ℝ) := ∫ u, A (u,z) ∂P
  have hA : Integrable A (P.prod R) := he.symm.integrable_comp_of_integrable hG
  calc
    _ = ∫ y, A y ∂P.prod R := (he.symm.integral_comp' G).symm
    _ = ∫ z, L z ∂R := integral_prod_symm A hA
    _ = ∫ y, L y.2 ∂P.prod R := by
      symm
      simpa only [one_mul,integral_const,probReal_univ,one_smul] using
        (integral_prod_mul (μ := P) (ν := R) (fun _ : ℝ => (1:ℝ)) L)
    _ = ∫ x, L (e x).2 ∂repetitions (Fin (n+1)) P := (he.integral_comp' fun y => L y.2).symm
    _ = _ := by simp only [L,A,hU]

/-- Expectations of functions on disjoint coordinate blocks factor. -/
theorem projected_block_mul_integral {I : Type} [Fintype I]
    (S : I → Prop) [DecidablePred S] {P : Measure ℝ} [IsProbabilityMeasure P]
    (f : ({i // S i} → ℝ) → ℝ) (g : ({i // ¬ S i} → ℝ) → ℝ) :
    (∫ x, f (fun i => x i.1)*g (fun i => x i.1) ∂repetitions I P) =
      (∫ x, f x ∂repetitions {i // S i} P)*(∫ y, g y ∂repetitions {i // ¬ S i} P) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) S
  let p₁ := repetitions {i // S i} P
  let p₂ := repetitions {i // ¬ S i} P
  have h : MeasurePreserving e (repetitions I P) (p₁.prod p₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I => P) S
  calc
    _ = ∫ y, f y.1*g y.2 ∂p₁.prod p₂ := h.integral_comp' (fun y => f y.1*g y.2)
    _ = _ := integral_prod_mul f g

/-- A product of integrable tests on disjoint coordinate blocks is integrable. -/
theorem projected_block_mul_integrable {I : Type} [Fintype I]
    (S : I → Prop) [DecidablePred S] {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ({i // S i} → ℝ) → ℝ} {g : ({i // ¬ S i} → ℝ) → ℝ}
    (hf : Integrable f (repetitions {i // S i} P)) (hg : Integrable g (repetitions {i // ¬ S i} P)) :
    Integrable (fun x => f (fun i => x i.1)*g (fun i => x i.1)) (repetitions I P) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) S
  let p₁ := repetitions {i // S i} P
  let p₂ := repetitions {i // ¬ S i} P
  have h : MeasurePreserving e (repetitions I P) (p₁.prod p₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I => P) S
  have hi : Integrable (fun z : ({i // S i} → ℝ) × ({i // ¬ S i} → ℝ) => f z.1*g z.2)
      (p₁.prod p₂) := hf.mul_prod hg
  exact h.integrable_comp_of_integrable hi

end
end V8.RealModel
