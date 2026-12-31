import V8Math.LinearPolicy
import V8Math.NoExactRead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace LinearPolicy

variable {N m : ℕ} {μ ε : ℝ} {P : Measure ℝ}

theorem cap_no_read (seed : QuerySeed) (d : LinearPolicy (Fin N) m seed.space)
    (hc : ∀ p, HalfCap (d.realized p)) (hp : InBand μ ε P)
    {f : seed.space × (Fin m → ℝ) → ℝ} (hf : Measurable f) :
    ∀ᵐ p ∂seed.law.prod (copies P N), ∀ i, p.2 i ≠ f (p.1,d.record p) := by
  let _ := hp.1
  apply ae_all_iff.mpr
  intro i
  have hm : MeasurableSet {p : seed.space × (Fin N → ℝ) | p.2 i ≠ f (p.1,d.record p)} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      (hf.comp (measurable_fst.prodMk d.record_meas))).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply ae_of_all
  intro s
  have h₀ := no_exact_standard (d.adaptive s) (fun x => hc (s,x))
    (d := fun y => f (s,y)) (hf.comp (measurable_const.prodMk measurable_id)) i
  have he : ∀ᵐ x ∂gaussianRows (Fin N), x i ≠ f (s,d.record (s,x)) := by
    simpa only [d.recordAnswers_eq] using h₀
  exact (copies_ac hp.ac_standard N).ae_le he

theorem cap_no_read_choice (seed : QuerySeed) (d : LinearPolicy (Fin N) m seed.space)
    (hc : ∀ p, HalfCap (d.realized p)) (hp : InBand μ ε P)
    {f : seed.space × (Fin m → ℝ) → ℝ} (hf : Measurable f)
    (index : seed.space × (Fin m → ℝ) → Fin N) :
    ∀ᵐ p ∂seed.law.prod (copies P N), p.2 (index (p.1,d.record p)) ≠ f (p.1,d.record p) :=
  (cap_no_read seed d hc hp hf).mono fun _ hv => hv _

end LinearPolicy

end
end V8.RealModel
