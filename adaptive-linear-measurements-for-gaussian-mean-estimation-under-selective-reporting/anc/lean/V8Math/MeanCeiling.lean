import V8Math.MillSlice

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure MeanCeiling {X : Type} [MeasurableSpace X] (P : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  int : Integrable f P
  bound : (∫ x, f x ∂P) ≤ a

namespace MeanCeiling
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} {Q : Measure Y} {f g : X → ℝ} {a b : ℝ}

theorem relax (h : MeanCeiling P f a) (hab : a ≤ b) : MeanCeiling P f b :=
  ⟨h.int,h.bound.trans hab⟩

theorem add (h : MeanCeiling P f a) (k : MeanCeiling P g b) :
    MeanCeiling P (fun x => f x+g x) (a+b) :=
  ⟨h.int.add k.int,by rw [integral_add h.int k.int];exact add_le_add h.bound k.bound⟩

theorem scale (h : MeanCeiling P f a) (hb : 0 ≤ b) :
    MeanCeiling P (fun x => b*f x) (b*a) :=
  ⟨h.int.const_mul _,by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left h.bound hb⟩

theorem dominate (h : MeanCeiling P f a) (mg : Measurable g) (hg : ∀ x, |g x| ≤ f x) :
    MeanCeiling P g a := by
  have hi := h.int.mono' mg.aestronglyMeasurable (ae_of_all _ hg)
  exact ⟨hi,(integral_mono hi h.int (fun x => (le_abs_self _).trans (hg x))).trans h.bound⟩

theorem diff {w : X → ℝ} (h : MeanCeiling P w a) (hf : Integrable f P) (hg : Integrable g P)
    (he : ∀ x, |f x-g x| ≤ w x) :
    |(∫ x, f x ∂P)-(∫ x, g x ∂P)| ≤ a := by
  rw [← integral_sub hf hg]
  exact (abs_integral_le_integral_abs).trans ((integral_mono (hf.sub' hg).abs h.int he).trans h.bound)

theorem const (P : Measure X) [IsProbabilityMeasure P] (a : ℝ) :
    MeanCeiling P (fun _ => a) a :=
  ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul]⟩

theorem fst [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (hf : MeanCeiling P f a) : MeanCeiling (P.prod Q) (fun x => f x.1) a :=
  ⟨measurePreserving_fst.integrable_comp_of_integrable hf.int,
    by rw [integral_fun_fst f,probReal_univ,one_smul];exact hf.bound⟩

theorem snd [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (hf : MeanCeiling P f a) : MeanCeiling (Q.prod P) (fun x => f x.2) a :=
  ⟨measurePreserving_snd.integrable_comp_of_integrable hf.int,
    by rw [integral_fun_snd f,probReal_univ,one_smul];exact hf.bound⟩

theorem restricted [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : Set Y}
    (hf : MeanCeiling P f a) (ha : 0 ≤ a) (hs : MeasurableSet s) (hb : Q.real s ≤ b) :
    MeanCeiling (Q.prod P) (fun x => s.indicator (fun _ => f x.2) x.1) (b*a) := by
  have hi : Integrable (s.indicator (1 : Y → ℝ)) Q := (integrable_const _).indicator hs
  have he : (fun x : Y × X => s.indicator (fun _ => f x.2) x.1) =
      fun x => s.indicator (1 : Y → ℝ) x.1*f x.2 := by
    ext x;by_cases h : x.1 ∈ s <;> simp [h]
  rw [he]
  refine ⟨hi.mul_prod hf.int,?_⟩
  rw [integral_prod_mul,integral_indicator_one hs]
  exact (mul_le_mul_of_nonneg_left hf.bound measureReal_nonneg).trans
    (mul_le_mul_of_nonneg_right hb ha)

end MeanCeiling

end
end V8.RealModel
