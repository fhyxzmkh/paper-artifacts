import V8Math.SteinPairChange

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b g : (J → ℝ) → ℝ}

def shiftPost (b : (J → ℝ) → ℝ) (u : J → ℝ) (a : ℝ) (z : J → ℝ) := b (z+a • u)
def postGap (b : (J → ℝ) → ℝ) (u : J → ℝ) (a : ℝ) (z : J → ℝ) := shiftPost b u a z-b z

omit [Fintype J] in
theorem shiftPost_meas (mb : Measurable b) (u : J → ℝ) (a : ℝ) : Measurable (shiftPost b u a) :=
  mb.comp (measurable_id'.add_const _)

omit [Fintype J] in
theorem shiftPost_bound (hb : UniformBound b) (u : J → ℝ) (a : ℝ) :
    UniformBound (shiftPost b u a) := hb.comp (fun z => z+a • u)

theorem shifted_posterior (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (u : J → ℝ) (a : ℝ) (mg : Measurable g) (hg : UniformBound g) :
    (∫ x, (fairSign x-shiftPost b u a (steinRead B x))*g (steinRead B x)*
      r.relative d (rowMix B u) a x ∂r.law d) = 0 := by
  have ht := steinRead_meas B
  let F := fun x : Bool × (J → ℝ) => (fairSign x-shiftPost b u a x.2)*g x.2
  have mF : Measurable F :=
    (fairSign_meas.sub ((shiftPost_meas h.1 u a).comp measurable_snd)).mul (mg.comp measurable_snd)
  have hF : UniformBound F := (fairSign_bound.sub
    ((shiftPost_bound hb u a).comp Prod.snd)).mul (hg.comp Prod.snd)
  have he := (r.pair_change ho hd u a mF hF).2
  have hi : Integrable (fun x => undoShift u a g (steinRead B x)) (r.law d) :=
    (r.pair_change ho hd u a (g := fun x => g x.2)
      (mg.comp measurable_snd) (hg.comp Prod.snd)).1
  have hm := h.centered ht fairSign_meas fairSign_bound hb (undoShift_meas u a mg) hi
  apply Eq.trans _ hm
  apply Eq.trans he.symm
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [undoShift,F,shiftPost,sub_add_cancel,fairSign,mul_assoc]

end
end V8.RealModel
