import V8Math.ReverseTransfer

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

def windowClip (B z : ℝ) := max (-B) (min z B)

variable {B μ : ℝ}

theorem windowClip_meas (B : ℝ) : Measurable (windowClip B) :=
  measurable_const.max (measurable_id'.min measurable_const)

theorem windowClip_abs (hB : 0 ≤ B) (z : ℝ) : |windowClip B z| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem windowClip_le (hμ : |μ| ≤ B) (z : ℝ) : (windowClip B z-μ)^2 ≤ (z-μ)^2 := by
  have hp := (abs_nonneg _).trans hμ
  obtain ⟨hl,hu⟩ := abs_le.mp hμ
  rcases le_total z (-B) with h|h
  · rw [windowClip,max_eq_left ((min_le_left _ _).trans h)]
    nlinarith
  rcases le_total z B with hz|hz
  · rw [windowClip,min_eq_left hz,max_eq_right h]
  rw [windowClip,min_eq_right hz,max_eq_right (by linarith)]
  nlinarith

theorem windowClip_bound (hμ : |μ| ≤ B) (z : ℝ) :
    (windowClip B z-μ)^2 ∈ Icc (0:ℝ) (4*B^2) := by
  have hp := (abs_nonneg _).trans hμ
  have hh := (abs_sub (windowClip B z) μ).trans (add_le_add (windowClip_abs hp _) hμ)
  refine ⟨sq_nonneg _,?_⟩
  nlinarith [sq_abs (windowClip B z-μ),pow_le_pow_left₀ (abs_nonneg _) hh 2]

theorem window_transfer {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {η : ℝ}
    (ha : Q ≪ P) (he : 0 ≤ η) (hk : klDiv P Q ≤ ENNReal.ofReal η)
    (hμ : |μ| ≤ B) {f : Ω → ℝ} (mf : Measurable f)
    (hf : Integrable (fun x => (f x-μ)^2) Q) :
    (∫ x, (windowClip B (f x)-μ)^2 ∂P) ≤ (∫ x, (f x-μ)^2 ∂Q) + 4*B^2*√η := by
  have hm : Measurable (fun x => (windowClip B (f x)-μ)^2) :=
    (((windowClip_meas _).comp mf).sub_const _).pow_const _
  have hb (x : Ω) := windowClip_bound hμ (f x)
  have hi : Integrable (fun x => (windowClip B (f x)-μ)^2) Q :=
    Integrable.of_bound hm.aestronglyMeasurable (4*B^2)
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2)
  have h := reverse_transfer ha he hk (by positivity) hm hb
  exact h.trans (add_le_add (integral_mono hi hf (fun _ => windowClip_le hμ _)) le_rfl)

end
end V8.RealModel
