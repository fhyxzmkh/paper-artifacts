import Paper.FiniteRiskCertificate
import Paper.FiniteRiskThresholdGain

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Paper

open ScalarRisk

/-- A rational prior used to certify the actual Table 4 threshold experiment at n=32. -/
def table4_threshold_prior_32 (r : Fin 33) : ℚ :=
  if r.val = 16 then 18169321 / 10^9
  else if r.val = 0 ∨ r = Fin.last 32 then 981830679 / (2 * 10^9) else 0

private theorem table4_threshold_prior_nonneg (r : Fin 33) : 0 ≤ table4_threshold_prior_32 r := by
  unfold table4_threshold_prior_32
  split
  · norm_num
  · split <;> norm_num

private theorem table4_threshold_prior_sum : ∑ r, table4_threshold_prior_32 r = 1 := by
  decide +kernel

private def thresholdReference : ℚ := 346214 / 1838953

private theorem threshold_gain_reference (t : Fin 64) :
    |(tableThresholdMask 64 4 39).gain t - (thresholdReference : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := table4_threshold_gain_bounds t
  norm_num [thresholdReference]
  constructor <;> linarith only [hLo, hHi]

theorem table4_threshold_RiskCertificate_32 (t : Fin 64) :
    let g := (tableThresholdMask 64 4 39).gain t
    let p r := (table4_threshold_prior_32 r : ℝ)
    let m := scalarMass 32 g
    let d := posteriorMean p m (scalarTarget 32) (fun _ => 1 / 2)
    (0.10063584 : ℝ) ≤ priorError p m (scalarTarget 32) d ∧
      priorError p m (scalarTarget 32) d ≤ Rn 32 g ∧
      Rn 32 g ≤ worstError m (scalarTarget 32) d ∧
      worstError m (scalarTarget 32) d ≤ 0.10063587 := by
  obtain ⟨hLo, hHi⟩ := table4_threshold_gain_bounds t
  refine scalarPosteriorCertificate_of_rat table4_threshold_prior_32
    table4_threshold_prior_nonneg table4_threshold_prior_sum
    (a := 100635849 / 10^9) (b := 10063586 / 10^8) (e := 1 / 10^9)
    ⟨(by norm_num : (0 : ℝ) ≤ 0.188266910572).trans hLo,
      hHi.trans (by norm_num)⟩ ?_ (by norm_num) (by norm_num) (threshold_gain_reference t)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [thresholdReference, Set.mem_Icc]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

theorem table4_threshold_rounded_upper_32 (t : Fin 64) :
    let g := (tableThresholdMask 64 4 39).gain t
    let m := scalarMass 32 g
    let d := posteriorMean (fun r => (table4_threshold_prior_32 r : ℝ)) m (scalarTarget 32) (fun _ => 1 / 2)
    worstError m (scalarTarget 32) d ∈ Set.Ioo 0.1006355 0.1006365 := by
  dsimp only
  obtain ⟨h₁,h₂,h₃,h₄⟩ := table4_threshold_RiskCertificate_32 t
  exact ⟨(by norm_num : (0.1006355 : ℝ) < 0.10063584).trans_le (h₁.trans (h₂.trans h₃)),
    h₄.trans_lt (by norm_num)⟩

end Paper
