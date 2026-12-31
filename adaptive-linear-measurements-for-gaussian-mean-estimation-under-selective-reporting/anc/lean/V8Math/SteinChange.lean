import V8Math.SteinUndo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace RampField
variable {I J : Type} [Fintype I] [Fintype J] (r : RampField I)
    {d : ℝ} {B : J → I → ℝ} {g : (J → ℝ) → ℝ}

theorem relative_change (ho : OrthoRows B) (hd : 0 < d) (u : J → ℝ) (a : ℝ)
    (mg : Measurable g) (hg : UniformBound g) :
    Integrable (fun x => undoShift u a g (observeRows B x)) (r.law d) ∧
    (∫ x, undoShift u a g (observeRows B x) ∂r.law d) =
      ∫ x, g (observeRows B x)*r.relative d (rowMix B u) a x ∂r.law d := by
  let v := rowMix B u
  let h := fun x => g (observeRows B x)*exp (a*rowRead u (observeRows B x)+a^2*rowRead u u/2)
  have hm : Measurable h := (mg.comp (observeRows_meas B)).mul
    ((((rowRead_meas u).comp (observeRows_meas B)).const_mul a).add_const _).exp
  have he : (fun x => undoShift u a g (observeRows B x)) =
      fun x => h (x+ -(a • v)) := by
    ext x
    have hsub : observeRows B (x+ -(a • v)) = observeRows B x-a • u := by
      rw [← neg_smul,observe_line,show observeRows B v = u from orth_mix_read ho u,
        neg_smul,sub_eq_add_neg]
    simp only [h,hsub,undoShift]
  have hi : Integrable (fun x => g (observeRows B x)*r.relative d v a x) (r.law d) :=
    ((hg.comp (observeRows B)).mul (r.relative_bound hd v a)).integrable
      ((mg.comp (observeRows_meas B)).mul (r.relative_meas d v a))
  have hh : (fun x => h x*r.shift d (-(a • v)) x) =
      fun x => g (observeRows B x)*r.relative d v a x := funext (r.undo_factor ho d u a g)
  rw [he,(r.translated d (-(a • v))).expect_int (measurable_id'.add_const _) hm,
    r.translate_test d _ hm,hh]
  exact ⟨hi,rfl⟩

end RampField

end
end V8.RealModel
