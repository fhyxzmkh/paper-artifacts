import V8Math.CoinBayes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

def level (f : Encoder) (z : ℝ) := {x | coin z < f.f x}
def chance (f : Encoder) (P : Measure ℝ) (z : ℝ) := P.real (f.level z)

theorem level_meas (f : Encoder) (z : ℝ) : MeasurableSet (f.level z) :=
  measurableSet_lt measurable_const f.meas

theorem integrable (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable f.f P := by
  apply Integrable.of_bound f.meas.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (f.valid x).1]
    exact (f.valid x).2

theorem layer (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hi : Integrable g P) :
    Integrable (fun z => ∫ x in f.level z, g x ∂P) uniformCoin ∧
    (∫ z, ∫ x in f.level z, g x ∂P ∂uniformCoin) = (∫ x, g x * f.f x ∂P) := by
  let S := {p : ℝ × ℝ | coin p.2 < f.f p.1}
  have hs : MeasurableSet S := measurableSet_lt (coin_meas.comp measurable_snd)
    (f.meas.comp measurable_fst)
  let h (p : ℝ × ℝ) := S.indicator (fun t => g t.1) p
  have hh : Integrable h (P.prod uniformCoin) := (hi.comp_fst uniformCoin).indicator hs
  have e₁ (z : ℝ) : (∫ x, h (x,z) ∂P) = ∫ x in f.level z, g x ∂P := by
    rw [← integral_indicator (f.level_meas z)]
    rfl
  have e₂ (x : ℝ) : (∫ z, h (x,z) ∂uniformCoin) = g x * f.f x := by
    have he : (fun z => h (x,z)) = {z | coin z < f.f x}.indicator (fun _ => g x) := by
      funext z
      simp [h,S,Set.indicator]
    rw [he,integral_indicator_const _ (measurableSet_lt coin_meas measurable_const),
      coin_success _ (f.valid x),smul_eq_mul,mul_comm]
  simp_rw [← e₁]
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hh,integral_prod _ hh]
  simp_rw [e₂]

theorem chance_integral (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable (f.chance P) uniformCoin ∧
    (∫ z, f.chance P z ∂uniformCoin) = ∫ x, f.f x ∂P := by
  have h := f.layer P (integrable_const (1:ℝ))
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul,chance] using! h

end Encoder

theorem signed_event {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (mg : Measurable g) (bg : ∀ x, |g x| ≤ 1) (hg : (∫ x, g x ∂P) = 0)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in S, g x ∂P) ≤ min (P.real S) (1-P.real S) := by
  have hi := Integrable.of_bound (μ := P) mg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact bg x)
  have hh := integral_add_compl hs hi
  have h₁ := integral_mono (hi.integrableOn (s := S)) (integrable_const (1:ℝ))
    (fun x => (abs_le.mp (bg x)).2)
  have h₂ := integral_mono (integrable_const (-1:ℝ)) (hi.integrableOn (s := Sᶜ))
    (fun x => (abs_le.mp (bg x)).1)
  rw [setIntegral_const,smul_eq_mul,mul_one] at h₁
  rw [setIntegral_const,smul_eq_mul,measureReal_compl hs,probReal_univ] at h₂
  exact le_min h₁ (by linarith)

end
end V8.RealModel
