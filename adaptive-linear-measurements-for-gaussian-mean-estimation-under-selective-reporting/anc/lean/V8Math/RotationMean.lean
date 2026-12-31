import V8Math.RotateRows
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ]

def angleMeanPair (u : RowPair κ → ℝ) (r : RowPair κ) :=
  ∫ t in (0:ℝ)..π/2, u (rotateRows t r)

theorem angleMeanPair_integral {u : RowPair κ → ℝ} (hc : Continuous u)
    (hi : Integrable u (pairRows κ)) :
    Integrable (angleMeanPair u) (pairRows κ) ∧
    (∫ r, angleMeanPair u r ∂pairRows κ) = π/2 * ∫ r, u r ∂pairRows κ := by
  let w := (volume : Measure ℝ).restrict (Ioc 0 (π/2))
  let H := fun p : ℝ × RowPair κ => u (rotateRows p.1 p.2)
  have mh : Measurable H := (hc.comp (rotateRows_cont κ)).measurable
  have hh : Integrable H (w.prod (pairRows κ)) := by
    apply (integrable_prod_iff mh.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (rotateRows_preserving κ t).integrable_comp_of_integrable hi,?_⟩
    have he (t : ℝ) : (∫ x, ‖H (t,x)‖ ∂pairRows κ) = ∫ x, ‖u x‖ ∂pairRows κ :=
      (preserved_integral (rotateRows_preserving κ t) hc.measurable.norm).symm
    simp_rw [he]
    exact integrable_const _
  have he : angleMeanPair u = fun r => ∫ t, H (t,r) ∂w := by
    funext r
    rw [angleMeanPair,intervalIntegral.integral_of_le (by positivity)]
  rw [he]
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hh,integral_prod _ hh]
  have hx (t : ℝ) : (∫ r, H (t,r) ∂pairRows κ) = ∫ r, u r ∂pairRows κ :=
    (preserved_integral (rotateRows_preserving κ t) hc.measurable).symm
  simp_rw [hx]
  unfold w
  rw [← intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]

theorem angleMeanPair_compare {u v : RowPair κ → ℝ} (cu : Continuous u) (cv : Continuous v)
    (hu : Integrable u (pairRows κ)) (hv : Integrable v (pairRows κ))
    (hle : ∀ r, 4*angleMeanPair u r ≤ angleMeanPair v r) :
    4*(∫ r, u r ∂pairRows κ) ≤ ∫ r, v r ∂pairRows κ := by
  obtain ⟨iu,eu⟩ := angleMeanPair_integral cu hu
  obtain ⟨iv,ev⟩ := angleMeanPair_integral cv hv
  have h := integral_mono (iu.const_mul 4) iv hle
  rw [integral_const_mul,eu,ev,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem rowDifference_energy {F : (κ → ℝ) → ℝ} (hf : MemLp F 2 (gaussianRows κ)) :
    Integrable (fun r => rowDifference F r ^ 2) (pairRows κ) ∧
    (∫ r, rowDifference F r ^ 2 ∂pairRows κ) =
      2*((∫ x, F x^2 ∂gaussianRows κ) - (∫ x, F x ∂gaussianRows κ)^2) := by
  have hi := hf.integrable (by norm_num)
  have h1 := hf.integrable_sq.comp_fst (gaussianRows κ)
  have h2 := hf.integrable_sq.comp_snd (gaussianRows κ)
  have h3 := hi.mul_prod hi
  have h12 : Integrable (fun p : RowPair κ => F p.1^2 + F p.2^2) (pairRows κ) := h1.add h2
  have he (r : RowPair κ) : rowDifference F r ^ 2 = F r.1^2 + F r.2^2-2*(F r.1*F r.2) := by
    rw [rowDifference];ring
  simp_rw [he]
  refine ⟨h12.sub (h3.const_mul _),?_⟩
  rw [integral_sub h12 (h3.const_mul _)]
  unfold pairRows
  rw [integral_add h1 h2,integral_const_mul,
    integral_prod_mul F F,integral_prod _ h1,integral_prod _ h2]
  simp only [integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
