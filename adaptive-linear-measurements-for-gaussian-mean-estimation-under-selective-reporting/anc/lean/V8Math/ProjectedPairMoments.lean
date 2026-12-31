import V8Math.ProjectedProduct
import V8Math.FourthLp
import Mathlib.Probability.Independence.Basic

open Real MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace V8.RealModel
noncomputable section

theorem projected_pair_report_law {I : Type} [Fintype I] {P : Measure ℝ}
    [IsProbabilityMeasure P] {i j : I} (hij : i ≠ j) :
    MeasurePreserving (fun x : I → ℝ => (x i,x j)) (repetitions I P) (P.prod P) := by
  have mi := measurable_pi_apply i (X := fun _ : I => ℝ)
  have mj := measurable_pi_apply j (X := fun _ : I => ℝ)
  have hh := iIndepFun_pi (μ := fun _ : I => P) (X := fun _ => fun x => x)
    (fun _ => measurable_id'.aemeasurable)
  have h := (hh.indepFun hij).map_prod_eq_prod_map_map mi.aemeasurable mj.aemeasurable
  rw [(measurePreserving_eval (fun _ : I => P) i).map_eq,
    (measurePreserving_eval (fun _ : I => P) j).map_eq] at h
  exact ⟨mi.prodMk mj,h⟩

theorem projected_pair_exchange_raw {P : Measure ℝ} [IsProbabilityMeasure P]
    {s : ℝ → ℝ} (hs : FourthLp s P) (hz : (∫ u, s u ∂P) = 0) (c d : ℝ) :
    let I := ∫ u, s u^2 ∂P
    let J := ∫ u, s u^3 ∂P
    let K := ∫ u, s u^4 ∂P
    let U (x : ℝ × ℝ) := s x.1
    let V (x : ℝ × ℝ) := s x.2
    let W (x : ℝ × ℝ) := (U x-V x)^2
    let A (x : ℝ × ℝ) := c*U x+d*V x
    (∫ x, W x ∂P.prod P) = 2*I ∧
      (∫ x, W x*A x ∂P.prod P) = (c+d)*J ∧
      (∫ x, W x*(A x)^2 ∂P.prod P) = (c^2+d^2)*(K+I^2)-4*c*d*I^2 := by
  dsimp only
  let U (x : ℝ × ℝ) := s x.1
  let V (x : ℝ × ℝ) := s x.2
  have hu := hs.comp (measurePreserving_fst (μ := P) (ν := P))
  have hv := hs.comp (measurePreserving_snd (μ := P) (ν := P))
  have hi : Integrable (fun x => U x*V x) (P.prod P) := hs.integrable.mul_prod hs.integrable
  refine ⟨?_, ?_, ?_⟩
  · have he (x : ℝ × ℝ) : (s x.1-s x.2)^2 = U x^2+V x^2-2*(U x*V x) := by
      unfold U V; ring
    simp_rw [he]
    have hU : Integrable (fun x => U x^2) (P.prod P) := hu.second.integrable_sq
    have hV : Integrable (fun x => V x^2) (P.prod P) := hv.second.integrable_sq
    have hSum : Integrable (fun x => U x^2+V x^2) (P.prod P) := hU.add hV
    have hₘ : Integrable (fun x => 2*(U x*V x)) (P.prod P) := hi.const_mul 2
    rw [integral_sub hSum hₘ,integral_add hU hV,integral_const_mul]
    change (∫ x : ℝ × ℝ, s x.1^2 ∂P.prod P)+(∫ x : ℝ × ℝ, s x.2^2 ∂P.prod P) -
      2*(∫ x : ℝ × ℝ, s x.1*s x.2 ∂P.prod P) = _
    rw [integral_fun_fst (fun u => s u^2),integral_fun_snd (fun u => s u^2),integral_prod_mul s s,hz]
    simp only [probReal_univ,one_smul]
    ring
  · have he (x : ℝ × ℝ) : (s x.1-s x.2)^2*(c*s x.1+d*s x.2) =
        c*U x^3+d*V x^3+(d-2*c)*(U x^2*V x)+(c-2*d)*(U x*V x^2) := by
      unfold U V; ring
    have h₁ : Integrable (fun x => c*U x^3) (P.prod P) := hu.int_cube.const_mul _
    have h₂ : Integrable (fun x => d*V x^3) (P.prod P) := hv.int_cube.const_mul _
    have h₃ : Integrable (fun x => (d-2*c)*(U x^2*V x)) (P.prod P) :=
      (hs.second.integrable_sq.mul_prod hs.integrable).const_mul _
    have h₄ : Integrable (fun x => (c-2*d)*(U x*V x^2)) (P.prod P) :=
      (hs.integrable.mul_prod hs.second.integrable_sq).const_mul _
    simp_rw [he]
    have h₁₂ : Integrable (fun x => c*U x^3+d*V x^3) (P.prod P) := h₁.add h₂
    have h₁₂₃ : Integrable (fun x => c*U x^3+d*V x^3+(d-2*c)*(U x^2*V x)) (P.prod P) :=
      h₁₂.add h₃
    rw [integral_add h₁₂₃ h₄,integral_add h₁₂ h₃,integral_add h₁ h₂]
    simp_rw [integral_const_mul,U,V]
    rw [integral_fun_fst (fun u => s u^3),integral_fun_snd (fun u => s u^3),
      integral_prod_mul (fun t => s t^2) s,integral_prod_mul s (fun t => s t^2),hz]
    simp only [probReal_univ,one_smul]
    ring
  · have he (x : ℝ × ℝ) : (s x.1-s x.2)^2*(c*s x.1+d*s x.2)^2 =
        c^2*U x^4+d^2*V x^4+(2*c*(d-c))*(U x^3*V x)+(2*d*(c-d))*(U x*V x^3)+
          (c^2+d^2-4*c*d)*(U x^2*V x^2) := by
      unfold U V; ring
    have h₁ : Integrable (fun x => c^2*U x^4) (P.prod P) := hu.int_four.const_mul _
    have h₂ : Integrable (fun x => d^2*V x^4) (P.prod P) := hv.int_four.const_mul _
    have h₃ : Integrable (fun x => (2*c*(d-c))*(U x^3*V x)) (P.prod P) :=
      (hs.int_cube.mul_prod hs.integrable).const_mul _
    have h₄ : Integrable (fun x => (2*d*(c-d))*(U x*V x^3)) (P.prod P) :=
      (hs.integrable.mul_prod hs.int_cube).const_mul _
    have h₅ : Integrable (fun x => (c^2+d^2-4*c*d)*(U x^2*V x^2)) (P.prod P) :=
      (hs.second.integrable_sq.mul_prod hs.second.integrable_sq).const_mul _
    simp_rw [he]
    rw [integral_five h₁ h₂ h₃ h₄ h₅]
    simp_rw [integral_const_mul,U,V]
    rw [integral_fun_fst (fun u => s u^4),integral_fun_snd (fun u => s u^4),
      integral_prod_mul (fun t => s t^3) s,integral_prod_mul s (fun t => s t^3),
      integral_prod_mul (fun t => s t^2) (fun t => s t^2),hz]
    simp only [probReal_univ,one_smul]
    ring

end
end V8.RealModel
