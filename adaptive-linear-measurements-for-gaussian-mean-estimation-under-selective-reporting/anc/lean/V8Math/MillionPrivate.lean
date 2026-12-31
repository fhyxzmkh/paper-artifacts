import V8Math.BitDistance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

theorem candidate_distance (f : Encoder) (hf : Candidate f) :
    1000000*bitDistance (f.upper (-1)) (f.lower (-0.59)) ≤ 0.38 := by
  have hp := bit_pair_positive (f := f) (f.upper_mem (-1)) (f.lower_mem (-0.59)) hf.1
  rcases le_or_gt 0.001 (f.upper (-1)) with h|h
  · exact large_probability hf.1 hf.2.1 h (candidate_linear hf)
  · exact small_probability hp hf.1 h (candidate_linear hf) (fun _ => candidate_support hf)

theorem million_pair (f : Encoder) : f.HardPair 1000000 guaranteed :=
  orient (by norm_num) candidate_distance f

theorem individual_word (f : Encoder) (d : (Fin 1000000 → Bool) → ℝ) :
    ∃ x ∈ Icc (-1:ℝ) 1, ∃ y ∈ Icc (-1:ℝ) 1, ∃ P Q : Measure ℝ,
      InBand x (1/2) P ∧ InBand y (1/2) Q ∧
      0.028705 ≤ ((∫ z, (d (f.word 1000000 z)-x)^2 ∂privateLaw 1000000 P) +
        (∫ z, (d (f.word 1000000 z)-y)^2 ∂privateLaw 1000000 Q))/2 :=
  (million_pair f).word d

end PrivateBit

/-- Uniform in the measurable common encoder and count decoder. -/
theorem million_private_lower : 0.028705 ≤ privateRisk 1000000 (1/2) :=
  Encoder.private_lower PrivateBit.million_pair

theorem paper_private_finite : 0.0287 < privateRisk 1000000 (1/2) :=
  PrivateBit.bayes_numeric.1.trans_le million_private_lower

end
end V8.RealModel
