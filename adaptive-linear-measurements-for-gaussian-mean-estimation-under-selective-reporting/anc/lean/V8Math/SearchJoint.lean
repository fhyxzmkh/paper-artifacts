import V8Math.SearchVisit

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Search

variable {d : ℕ} {X : Type} [MeasurableSpace X]

theorem visitWeight_prod_meas (path : Finset (Fin d)) {q : X → Fin d → ℝ}
    (mq : ∀ j, Measurable (fun x => q x j)) :
    Measurable (fun z : X × Reports d => visitWeight path (q z.1) z.2) := by
  let E := {z : X × Reports d | z.2 ∈ visitEvent path (q z.1)}
  have he : E = ⋂ j : path, {z : X × Reports d | z.2 j < q z.1 j} := by
    ext z
    simp only [E,mem_ofPred_eq,visitEvent,mem_pi,mem_univ,true_implies,mem_iInter]
    constructor
    · intro h j
      simpa only [ite_eq_left j.property,mem_Iio] using h j
    · intro h j
      by_cases hj : j ∈ path
      · simpa only [ite_eq_left hj,mem_Iio] using h ⟨j,hj⟩
      · simp [hj]
  have mE : MeasurableSet E := by
    rw [he]
    exact MeasurableSet.iInter (fun j =>
      measurableSet_lt ((measurable_pi_apply (j:Fin d)).comp measurable_snd)
        ((mq j).comp measurable_fst))
  have mp : Measurable (fun x => visitProbability path (q x)) :=
    Finset.measurable_fun_prod path (fun j _ => mq j)
  exact (mp.inv.comp measurable_fst).indicator mE

/-- Weighted visits cancel in conditional expectation even for a data-dependent
policy on the full tree, before any budget truncation. -/
theorem visit_weight_conditional {μ : Measure X} [SFinite μ] (path : Finset (Fin d))
    {q : X → Fin d → ℝ} (mq : ∀ j, Measurable (fun x => q x j))
    {p : ℝ} (hp : 0 < p) (hq : ∀ x j, q x j ∈ Icc p 1)
    {a : X → ℝ} (ha : Integrable a μ) :
    (∫ z : X × Reports d, a z.1*visitWeight path (q z.1) z.2 ∂μ.prod (uniformSample d)) =
      ∫ x, a x ∂μ := by
  have hb : ∀ᵐ z : X × Reports d ∂μ.prod (uniformSample d),
      ‖visitWeight path (q z.1) z.2‖ ≤ (p^path.card)⁻¹ := by
    apply ae_of_all
    intro z
    have hW : p^path.card ≤ visitProbability path (q z.1) := by
      unfold visitProbability
      rw [← Finset.prod_const]
      gcongr with j hj
      exact (hq z.1 j).1
    unfold visitWeight
    by_cases hz : z.2 ∈ visitEvent path (q z.1)
    · rw [indicator_of_mem hz,Real.norm_of_nonneg (inv_nonneg.mpr ((pow_pos hp _).le.trans hW))]
      exact inv_anti₀ (pow_pos hp _) hW
    · rw [indicator_of_notMem hz,norm_zero]
      positivity
  have hi := (ha.comp_fst (uniformSample d)).mul_bdd (visitWeight_prod_meas path mq).aestronglyMeasurable hb
  rw [integral_prod _ hi]
  have heq (x : X) : (∫ u, a x*visitWeight path (q x) u ∂uniformSample d) = a x := by
    rw [integral_const_mul,visit_weight_mean path (fun j => ⟨hp.trans_le (hq x j).1,(hq x j).2⟩),mul_one]
  simp_rw [heq]

end Search
end
end V8.RealModel

