import V8Math.EqualRaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def equalRisk (n b : ℕ) (ε : ℝ) :=
  recordMinimax (equalRecord n b) (fun μ P => InBand μ ε P)

namespace EqualGroups

theorem common_records : CommonMass (equalRecord 100 10000 positive)
    (equalRecord 100 10000 negative) (1-variationBound) := by
  let _ := positive_band.1
  let _ := negative_band.1
  have hb : (0:ℕ) < 10000 := by decide
  let _ := standard_prob positive hb
  let _ := standard_prob negative hb
  obtain ⟨d,hd,h₁⟩ := plus_grouped
  obtain ⟨e,he,h₂⟩ := minus_grouped
  have hm := chi_common_power hd he h₁.le h₂.le 100
  have hp := restore_all positive 100 hb
  have hq := restore_all negative 100 hb
  have hh := hm.map hp.measurable
  rwa [hp.map_eq,hq.map_eq] at hh

theorem raw_variation : tvDist (equalRecord 100 10000 positive)
    (equalRecord 100 10000 negative)/2 < 0.0381 := by
  let _ := positive_band.1
  let _ := negative_band.1
  have h := common_records.variation
  exact h.trans_lt (by linarith [variation_lt])

theorem risk_lower : u^2*(1-variationBound) ≤ equalRisk 100 10000 (1/2) := by
  have hu : u ∈ Icc (-1:ℝ) 1 := ⟨by linarith [u_bounds.1],by linarith [u_bounds.2]⟩
  apply record_pair_lower (R := equalRecord 100 10000) (S := fun μ P => InBand μ (1/2) P)
    _ hu positive_band negative_band common_records
  intro μ P hp
  let _ := hp.1
  infer_instance

end EqualGroups

/-- Last assertion of the finite theorem, including randomized measurable decoders. -/
theorem paper_equal : 0.153 < equalRisk 100 10000 (1/2) :=
  EqualGroups.risk_gt.trans_le EqualGroups.risk_lower

end
end V8.RealModel
