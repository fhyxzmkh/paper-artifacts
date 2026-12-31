import V8Math.BitRange
import V8Math.EqualRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem coin_layer (P : Measure ℝ) [IsProbabilityMeasure P] (f : Encoder) :
    (P.prod uniformCoin).real {z | coin z.2 < f.f z.1} = ∫ x, f.f x ∂P := by
  let A := {z : ℝ × ℝ | coin z.2 < f.f z.1}
  have ma : MeasurableSet A := measurableSet_lt (coin_meas.comp measurable_snd)
    (f.meas.comp measurable_fst)
  have hi : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) (P.prod uniformCoin) :=
    (integrable_const (1:ℝ) (μ := P.prod uniformCoin)).indicator ma
  rw [← integral_indicator_one ma,integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he : (fun y => A.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      {y | coin y < f.f x}.indicator (1 : ℝ → ℝ) := by
    funext y
    simp [A,indicator]
  dsimp only
  rw [he,integral_indicator_one (measurableSet_lt coin_meas measurable_const),coin_success _ (f.valid x)]

namespace Encoder

def bit (f : Encoder) (z : ℝ × ℝ) : Bool := if coin z.2 < f.f z.1 then true else false
def single (f : Encoder) (P : Measure ℝ) := (P.prod uniformCoin).map f.bit

theorem bit_meas (f : Encoder) : Measurable f.bit :=
  Measurable.ite (measurableSet_lt (coin_meas.comp measurable_snd)
    (f.meas.comp measurable_fst)) measurable_const measurable_const

instance single_prob (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (f.single P) :=
  (Measure.isProbabilityMeasure_map_iff f.bit_meas.aemeasurable).mpr inferInstance

def word (f : Encoder) (n : ℕ) (z : Reports n × Reports n) (i : Fin n) : Bool :=
  f.bit (z.1 i,z.2 i)

theorem word_law (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (f.word n) (privateLaw n P) (copies (f.single P) n) := by
  have h := measurePreserving_pi (fun _ : Fin n => P.prod uniformCoin)
    (fun _ => f.single P) (f := fun _ => f.bit) (fun _ => ⟨f.bit_meas,rfl⟩)
  exact h.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => P) (fun _ => uniformCoin)).symm

theorem single_prob_true (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (f.single P).real {true} = ∫ x, f.f x ∂P := by
  have he : f.bit ⁻¹' {true} = {z | coin z.2 < f.f z.1} := by
    ext z
    simp [bit]
  rw [Measure.real_def,single,Measure.map_apply f.bit_meas (measurableSet_singleton _),he]
  exact coin_layer P f

theorem single_prob_false (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (f.single P).real {false} = 1 - ∫ x, f.f x ∂P := by
  have he : ({true} : Set Bool)ᶜ = {false} := by ext b;cases b <;> simp
  rw [← he,measureReal_compl (measurableSet_singleton _),probReal_univ,single_prob_true]

theorem mean_range (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∫ x, f.f x ∂P) ∈ Icc (0:ℝ) 1 := by
  have h : 0 ≤ (f.single P).real {false} := measureReal_nonneg
  rw [single_prob_false] at h
  exact ⟨by rw [← single_prob_true f P];exact measureReal_nonneg,by linarith⟩

end Encoder

def onesCount {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, if b i then 1 else 0

theorem word_hits (f : Encoder) (n : ℕ) (z : Reports n × Reports n) :
    onesCount (f.word n z) = hits (coinScores f) 0 z := by
  simp [onesCount,Encoder.word,Encoder.bit,hits,coinScores,sub_pos]

end
end V8.RealModel
