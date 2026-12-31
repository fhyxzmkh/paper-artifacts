import V8Math.UniformBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : ℝ → X → ℝ}

def ParamControl (μ : Measure X) (F : ℝ → X → ℝ) : Prop :=
  ∃ b : X → ℝ, Integrable b μ ∧ ∀ t x, |F t x| ≤ b x

theorem ParamControl.of_bound [IsFiniteMeasure μ]
    (h : UniformBound (Function.uncurry F)) : ParamControl μ F := by
  obtain ⟨M,_,hM⟩ := h
  exact ⟨_,integrable_const M,fun t x => hM (t,x)⟩

theorem ParamControl.of_integrable {f : X → ℝ} (hf : Integrable f μ) :
    ParamControl μ (fun _ => f) :=
  ⟨_,hf.abs,fun _ _ => le_rfl⟩

theorem ParamControl.add (hF : ParamControl μ F) (hG : ParamControl μ G) :
    ParamControl μ (fun t x => F t x + G t x) := by
  obtain ⟨b,hb,h⟩ := hF
  obtain ⟨c,hc,k⟩ := hG
  exact ⟨_,hb.add hc,fun t x => (abs_add_le _ _).trans (add_le_add (h t x) (k t x))⟩

theorem ParamControl.sub (hF : ParamControl μ F) (hG : ParamControl μ G) :
    ParamControl μ (fun t x => F t x - G t x) := by
  obtain ⟨b,hb,h⟩ := hF
  obtain ⟨c,hc,k⟩ := hG
  exact ⟨_,hb.add hc,fun t x => (abs_sub _ _).trans (add_le_add (h t x) (k t x))⟩

theorem ParamControl.mul_right (hF : ParamControl μ F)
    (hG : UniformBound (Function.uncurry G)) : ParamControl μ (fun t x => F t x*G t x) := by
  obtain ⟨b,hb,h⟩ := hF
  obtain ⟨M,_,k⟩ := hG
  refine ⟨_,hb.mul_const M,fun t x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h t x) (k (t,x)) (abs_nonneg _) ((abs_nonneg _).trans (h t x))

theorem ParamControl.mul_left (hF : ParamControl μ F)
    (hG : UniformBound (Function.uncurry G)) : ParamControl μ (fun t x => G t x*F t x) := by
  simp_rw [mul_comm (G _ _)]
  exact hF.mul_right hG

theorem ParamControl.sum {ι : Type*} [Fintype ι] {u : ι → ℝ → X → ℝ}
    (h : ∀ i, ParamControl μ (u i)) : ParamControl μ (fun t x => ∑ i, u i t x) := by
  unfold ParamControl at h
  choose b hb h using h
  exact ⟨fun x => ∑ i, b i x,integrable_finsetSum _ (fun i _ => hb i),
    fun t x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i t x)⟩

theorem ParamControl.integrable (h : ParamControl μ F) (t : ℝ) (hm : Measurable (F t)) :
    Integrable (F t) μ := by
  obtain ⟨b,hb,h⟩ := h
  exact hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => h t x)

theorem controlled_deriv (hF : ParamControl μ F) (hG : ParamControl μ G)
    (mF : ∀ t, Measurable (F t)) (mG : ∀ t, Measurable (G t))
    (hd : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨b,hb,h⟩ := hG
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (s := Set.univ) univ_mem
    (Eventually.of_forall fun r => (mF r).aestronglyMeasurable)
    (hF.integrable _ (mF _)) (mG t).aestronglyMeasurable
    (ae_of_all _ fun x r _ => h r x) hb (ae_of_all _ fun x r _ => hd r x)).2

theorem bound_cos : UniformBound Real.cos := ⟨1,zero_le_one,Real.abs_cos_le_one⟩
theorem bound_sin : UniformBound Real.sin := ⟨1,zero_le_one,Real.abs_sin_le_one⟩

end
end V8.RealModel
