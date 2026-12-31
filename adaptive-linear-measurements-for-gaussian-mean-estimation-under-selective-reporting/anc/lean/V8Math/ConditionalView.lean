import V8Math.InputLikelihood
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {α Ω : Type} [mα : MeasurableSpace α] [mΩ : MeasurableSpace Ω]
  {Q : Measure α} [IsProbabilityMeasure Q] {P : Measure Ω} {T : α → Ω}

/-- A version of the conditional expectation on the output space. -/
def ConditionalView (T : α → Ω) (Q : Measure α) (f : α → ℝ) (A : Ω → ℝ) : Prop :=
  Measurable A ∧ (A ∘ T) =ᵐ[Q] condExp (mΩ.comap T) Q f

theorem conditionalView_exists (T : α → Ω) (Q : Measure α) (f : α → ℝ) :
    ∃ A, ConditionalView T Q f A := by
  have h : StronglyMeasurable[mΩ.comap T] (condExp (mΩ.comap T) Q f) :=
    stronglyMeasurable_condExp
  obtain ⟨A,hA,eq⟩ := h.exists_eq_measurable_comp
  exact ⟨A,hA.measurable,EventuallyEq.of_eq eq.symm⟩

omit [IsProbabilityMeasure Q] in
theorem conditionalView_lp {p : ENNReal} {f : α → ℝ} {A : Ω → ℝ}
    (ht : MeasurePreserving T Q P) (h : ConditionalView T Q f A)
    (hp : 1 ≤ p) (hf : MemLp f p Q) : MemLp A p P := by
  rw [← ht.map_eq, memLp_map_measure_iff h.1.aestronglyMeasurable ht.aemeasurable]
  exact (hf.condExp hp).ae_eq h.2.symm

theorem conditionalView_integral {f : α → ℝ} {A : Ω → ℝ}
    (ht : MeasurePreserving T Q P) (h : ConditionalView T Q f A) (hf : Integrable f Q)
    {s : Set Ω} (hs : MeasurableSet s) :
    (∫ z in s, A z ∂P) = ∫ r in T ⁻¹' s, f r ∂Q := by
  have hm : mΩ.comap T ≤ mα := ht.measurable.comap_le
  have hs' : MeasurableSet[mΩ.comap T] (T ⁻¹' s) := ⟨s,hs,rfl⟩
  rw [← ht.map_eq,setIntegral_map hs h.1.aestronglyMeasurable ht.aemeasurable,
    ← setIntegral_condExp hm hf hs']
  exact integral_congr_ae (ae_restrict_of_ae h.2)

theorem conditionalView_nonnegative {f : α → ℝ} (T : α → Ω)
    (hf : ∀ y, 0 ≤ f y) (Q : Measure α) :
    ∃ L, ConditionalView T Q f L ∧ ∀ z, 0 ≤ L z := by
  obtain ⟨A,hA,hE⟩ := conditionalView_exists T Q f
  have h0 : 0 ≤ᵐ[Q] condExp (mΩ.comap T) Q f := condExp_nonneg (ae_of_all _ hf)
  refine ⟨fun z => max (A z) 0,⟨hA.max measurable_const,?_⟩,fun z => le_max_right _ _⟩
  filter_upwards [hE,h0] with y hy h0y
  exact (max_eq_left (h0y.trans_eq hy.symm)).trans hy

theorem conditionalView_density [IsProbabilityMeasure P] {f : α → ℝ} {L : Ω → ℝ}
    (ht : MeasurePreserving T Q P) (h : ConditionalView T Q f L)
    (hf : MemLp f 2 Q) (h0 : ∀ y, 0 ≤ f y) (hL : ∀ z, 0 ≤ L z) :
    ProjectedDensity T (Q.withDensity (fun y => ENNReal.ofReal (f y))) P L := by
  have hi := hf.integrable (by norm_num)
  have hj := (conditionalView_lp ht h (by norm_num) hf).integrable (by norm_num)
  refine ⟨h.1,hL,?_⟩
  ext s hs
  rw [Measure.map_apply ht.measurable hs,withDensity_apply _ (ht.measurable hs),withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ h0),
    ← ofReal_integral_eq_lintegral_ofReal hj.restrict (ae_of_all _ hL),
    conditionalView_integral ht h hi hs]

end
end V8.RealModel
