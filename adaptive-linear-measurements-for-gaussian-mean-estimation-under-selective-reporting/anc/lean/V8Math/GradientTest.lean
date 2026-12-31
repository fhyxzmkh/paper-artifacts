import V8Math.RotationMean

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ] {G : (κ → ℝ) → κ → ℝ}

def rowEnergy (G : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) := ∑ i, G x i^2

theorem gradientTest_cont (hc : Continuous G) : Continuous (gradientTest G) := by
  unfold gradientTest rowRead
  fun_prop

theorem pairedSlope_cont (hc : Continuous G) : Continuous (pairedSlope G) :=
  (gradientTest_cont hc).neg.sub ((gradientTest_cont hc).comp continuous_swap)

theorem gradientTest_integral (hc : Continuous G)
    (hi : Integrable (rowEnergy G) (gaussianRows κ)) :
    Integrable (fun r => gradientTest G r ^ 2) (pairRows κ) ∧
      (∫ r, gradientTest G r ^ 2 ∂pairRows κ) = ∫ x, rowEnergy G x ∂gaussianRows κ := by
  have he (x : κ → ℝ) : (∫ y, gradientTest G (x,y)^2 ∂gaussianRows κ) = rowEnergy G x := by
    have h := rowRead_second standardG_memLp integral_id_gaussianReal (G x)
    rw [standardG_second,mul_one] at h
    exact h
  have hj : Integrable (fun r => gradientTest G r ^ 2) (pairRows κ) := by
    apply (integrable_prod_iff ((gradientTest_cont hc).pow 2).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (rowRead_lp standardG_memLp (G x)).integrable_sq,?_⟩
    simp only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),he]
    exact hi
  refine ⟨hj,?_⟩
  rw [pairRows,integral_prod _ hj]
  simp_rw [he]

theorem pairedSlope_integral (hc : Continuous G)
    (hi : Integrable (rowEnergy G) (gaussianRows κ)) :
    Integrable (fun r => pairedSlope G r ^ 2) (pairRows κ) ∧
      (∫ r, pairedSlope G r ^ 2 ∂pairRows κ) ≤ 4*(∫ x, rowEnergy G x ∂gaussianRows κ) := by
  obtain ⟨h1,he⟩ := gradientTest_integral hc hi
  have h2 : Integrable (fun r => gradientTest G r.swap ^ 2) (pairRows κ) := h1.swap
  have h3 : Integrable (fun r => 2*(gradientTest G r ^ 2 + gradientTest G r.swap ^ 2)) (pairRows κ) :=
    (h1.add h2).const_mul 2
  have hu (r : RowPair κ) :
      pairedSlope G r ^ 2 ≤ 2*(gradientTest G r ^ 2 + gradientTest G r.swap ^ 2) := by
    unfold pairedSlope
    linarith only [sq_nonneg (gradientTest G r-gradientTest G r.swap)]
  have h4 : Integrable (fun r => pairedSlope G r ^ 2) (pairRows κ) := by
    apply h3.mono' ((pairedSlope_cont hc).pow 2).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      change ‖pairedSlope G r ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hu r
  refine ⟨h4,(integral_mono h4 h3 hu).trans_eq ?_⟩
  have hswap : (∫ r, gradientTest G r.swap ^ 2 ∂pairRows κ) =
      ∫ r, gradientTest G r ^ 2 ∂pairRows κ :=
    integral_prod_swap (fun r => gradientTest G r^2)
  rw [integral_const_mul,integral_add h1 h2,hswap,he]
  ring

end
end V8.RealModel
