import BlockHistory
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal
namespace Polar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

theorem fresh_law (q : Policy E) (s : ℕ) :
    MeasurePreserving (Function.uncurry (fresh q s)) Γ γ := by
  have me : Measurable (Function.uncurry (fresh q s)) :=
    ((est_meas (play q s)).comp measurable_fst).add
      ((play q s).mr.comp (((play q s).mhist.comp measurable_fst).prodMk measurable_snd))
  refine ⟨me,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  erw [lintegral_map hf me,lintegral_prod _ (hf.comp me).aemeasurable]
  have h := adaptive_completion q s 1 hf
  simp only [one_smul] at h
  exact h

theorem fresh_average (q : Policy E) (s : ℕ) {f : E → ℝ}
    (mf : Measurable f) (hi : Integrable f γ) :
    Integrable (fun x => ∫ z, f (fresh q s x z) ∂γ) γ ∧
      (∫ x, ∫ z, f (fresh q s x z) ∂γ ∂γ) = ∫ x, f x ∂γ := by
  have law := fresh_law q s
  have h := (law.integrable_comp mf.aestronglyMeasurable).mpr hi
  refine ⟨h.integral_prod_left,?_⟩
  have e := integral_map law.measurable.aemeasurable
    (show AEStronglyMeasurable f ((Γ).map (Function.uncurry (fresh q s))) from
      mf.aestronglyMeasurable)
  rw [law.map_eq] at e
  exact (integral_prod _ h).symm.trans e.symm

theorem jump_sq (q : Policy E) {s t : ℕ} (hst : s ≤ t) (x : E) :
    Integrable (fun z => ‖jump q s t x z‖^2) γ ∧
    (∫ z, ‖jump q s t x z‖^2 ∂γ) ≤ t := by
  have h (z : E) := pow_le_pow_left₀ (norm_nonneg _) (jump_le q hst x z) 2
  have m := est_sq_int (play (frozen q x) t)
  have i : Integrable (fun z => ‖jump q s t x z‖^2) γ := by
    apply m.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h z
  exact ⟨i,(integral_mono i m h).trans (adaptive_energy _ _)⟩

end
end Polar

#print axioms Polar.fresh_law
#print axioms Polar.fresh_average
#print axioms Polar.jump_sq
