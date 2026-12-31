import V8Math.ConditionalView

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem scoreSum_memLp (ι : Type) [Fintype ι] {p : ENNReal} (hp : p ≠ ⊤) :
    MemLp scoreSum p (signInput ι 0) := by
  rw [signInput_zero]
  have h : MemLp (fun y => capBiasUnit*y - signStep y) p standardG := by
    have hy : MemLp (fun y => y) p standardG := memLp_id_gaussianReal' p hp
    have hs : MemLp signStep p standardG :=
      MemLp.of_bound signStep_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact signStep_bound y)
    exact (hy.const_mul _).sub hs
  apply memLp_finsetSum
  intro i _
  exact h.comp_measurePreserving ((measurePreserving_eval (fun _ : ι => standardG) i).comp
    (measurePreserving_fst (ν := standardG)))

theorem likelihood_exists {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∃ L : (κ → ℝ) → ℝ, ProjectedDensity (projectRows B) (signInput ι t) (gaussianRows κ) L ∧
      MemLp L 2 (gaussianRows κ) ∧
      ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L := by
  let _ := signInput_prob ι (show |(0:ℝ)| ≤ 1 by norm_num)
  have h0 : ∀ r : (ι → ℝ) × ℝ, 0 ≤ inputLikelihood t r :=
    fun r => sampleLikelihood_nonneg ht _
  obtain ⟨L,hL,hLp⟩ := conditionalView_nonnegative (projectRows B) h0 (signInput ι 0)
  have hd := conditionalView_density (projection_reference ho) hL (inputLikelihood_lp ι t) h0 hLp
  rw [← signInput_density ι ht] at hd
  exact ⟨L,hd,conditionalView_lp (projection_reference ho) hL (by norm_num)
    (inputLikelihood_lp ι t),hL⟩

theorem projectedScore_exists {B : κ → Option ι → ℝ} (ho : OrthoRows B) :
    ∃ A : (κ → ℝ) → ℝ, IsProjectedScore B A ∧ MemLp A 2 (gaussianRows κ) ∧
      Integrable (fun z => A z^4) (gaussianRows κ) ∧
      ConditionalView (projectRows B) (signInput ι 0) scoreSum A := by
  let _ := signInput_prob ι (show |(0:ℝ)| ≤ 1 by norm_num)
  obtain ⟨A,hA⟩ := conditionalView_exists (projectRows B) (signInput ι 0) scoreSum
  have ht := projection_reference ho
  have h2 := scoreSum_memLp ι (p := 2) (by norm_num)
  have h4 := scoreSum_memLp ι (p := ((4:ℕ):ENNReal)) (by norm_num)
  have ha4 := conditionalView_lp ht hA (by norm_num) h4
  refine ⟨A,⟨hA.1,fun _ hs => conditionalView_integral ht hA
    (h2.integrable (by norm_num)) hs⟩,conditionalView_lp ht hA (by norm_num) h2,?_,hA⟩
  have e (z : κ → ℝ) : ‖A z‖ ^ 4 = A z ^ 4 := by
    rw [Real.norm_eq_abs]
    exact (Even.pow_abs (by decide : Even 4) _)
  simpa only [e] using ha4.integrable_norm_pow'

end
end V8.RealModel
