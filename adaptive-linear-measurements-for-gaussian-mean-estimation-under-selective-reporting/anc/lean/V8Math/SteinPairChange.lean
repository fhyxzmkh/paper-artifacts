import V8Math.SteinDuo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}

abbrev steinRead (B : J → I → ℝ) := fairRead (observeRows B)

omit [Fintype J] in
theorem steinRead_meas (B : J → I → ℝ) : Measurable (steinRead B) :=
  fairRead_meas (observeRows_meas _)

namespace RampDuo

theorem pair_change (r : RampDuo I) (ho : OrthoRows B) (hd : 0 < d) (u : J → ℝ) (a : ℝ)
    {g : Bool × (J → ℝ) → ℝ} (mg : Measurable g) (hg : UniformBound g) :
    Integrable (fun x => undoShift u a (fun z => g (x.1,z)) (steinRead B x)) (r.law d) ∧
    (∫ x, undoShift u a (fun z => g (x.1,z)) (steinRead B x) ∂r.law d) =
      ∫ x, g (x.1,steinRead B x)*r.relative d (rowMix B u) a x ∂r.law d := by
  have hh (b : Bool) := (r.branch b).relative_change ho hd u a
    (g := fun z => g (b,z)) (mg.comp (tag_meas b)) (hg.comp (Prod.mk b))
  let T := fun x : Bool × (I → ℝ) => (x.1,steinRead B x)
  have hm : Measurable T := measurable_fst.prodMk (steinRead_meas B)
  have m₁ : Measurable (fun x => undoShift u a (fun z => g (x.1,z)) (steinRead B x)) :=
    measurable_from_prod_countable_right fun b =>
      (undoShift_meas u a (mg.comp (tag_meas b))).comp (observeRows_meas _)
  have m₂ : Measurable (fun x => g (x.1,steinRead B x)*r.relative d (rowMix B u) a x) :=
    (mg.comp hm).mul (r.relative_meas d _ _)
  have i₂ := ((hg.comp T).mul (r.relative_bound hd (rowMix B u) a)).integrable m₂ (μ := r.law d)
  have i₁ := (fairLaw_int (P := (r.branch true).law d) (Q := (r.branch false).law d) m₁).mpr
    ⟨(hh true).1,(hh false).1⟩
  refine ⟨i₁,?_⟩
  rw [law,fairLaw_mean m₁ i₁,fairLaw_mean m₂ i₂]
  exact congrArg (fun t : ℝ => t/2) (congrArg₂ (· + ·) (hh true).2 (hh false).2)

end RampDuo

end
end V8.RealModel
