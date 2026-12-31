import V8Math.ScreenCertifiedDesign
import V8Math.ProjectedFixedBandCertificate
import V8Math.BandPanelAssembly
import V8Math.StaticQuery

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace BandTableRow

def immediateCap (r : BandTableRow) : ℕ := 23*r.correctionSize/25

def thresholdMicros (r : BandTableRow) : ℕ := 10000*r.thresholdHundredths

theorem checkedDesign_geometry {r : BandTableRow} (hr : r ∈ bandPanelA ++ bandPanelB) :
    100 < r.pairThousands*1000 ∧ r.pairThousands*1000 ≤ 497000 ∧
    0 < r.retained ∧ r.retained ≤ 28 ∧ 100*(r.retained+4) ≤ r.pairThousands*1000+1-r.retained ∧
    0 < r.correctionSize ∧ r.immediateCap ≤ r.correctionSize ∧ 25*r.immediateCap=23*r.correctionSize := by
  have h : (bandPanelA ++ bandPanelB).all (fun r => decide
    (100 < r.pairThousands*1000 ∧ r.pairThousands*1000 ≤ 497000 ∧
    0 < r.retained ∧ r.retained ≤ 28 ∧ 100*(r.retained+4) ≤ r.pairThousands*1000+1-r.retained ∧
    0 < r.correctionSize ∧ r.immediateCap ≤ r.correctionSize ∧ 25*r.immediateCap=23*r.correctionSize)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem risk_le_of_checked_design (r : BandTableRow) (hr : r ∈ bandPanelA ++ bandPanelB)
    {N : ℕ} (hN : 10^6 ≤ N)
    (d : ScreenGrid.CheckedDesign (r.pairThousands*1000) r.retained r.correctionSize r.immediateCap r.thresholdMicros) :
    batchMinimax N r.queries 2 (1/2) ≤ d.riskBound := by
  let c := r.screenReadPlan hr (N:=N) (by omega)
  obtain ⟨hn,hn',hk,hk',hS,hR,hB,hEq⟩ := checkedDesign_geometry hr
  have hα : (r.immediateCap:ℝ)/r.correctionSize=23/25 := by
    have hR' : (r.correctionSize:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have he : (25:ℝ)*r.immediateCap=23*r.correctionSize := by exact_mod_cast hEq
    field_simp [hR']
    simpa only [mul_comm] using he
  have hC : c.threshold = ScreenGrid.micros r.thresholdMicros := by
    change (r.thresholdHundredths:ℝ)/100 = _
    simp [thresholdMicros,ScreenGrid.micros]
    ring
  have hQuota (μ : ℝ) (P : Measure ℝ) (hP : InBand μ (1/2) P) :
      (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
        ((r.immediateCap:ℝ)/c.correctionSize)) ≤ (1:ℝ)/10^10+2/10^8 := by
    change (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
      ((r.immediateCap:ℝ)/r.correctionSize)) ≤ _
    rw [hα]
    have hh := (r.screenReadPlan_quota hr hN le_rfl hP).le
    change (c.screenSeed.law.prod (copies P N)).real c.recordedQuotaFailure ≤ _
    exact hh.trans (by norm_num)
  exact c.screenedStrategy_risk_of_checked_design d hn hn' hk hk' hS hR hB hC hQuota

theorem risk_upper_of_checked_design (r : BandTableRow) (hr : r ∈ bandPanelA ++ bandPanelB)
    {N : ℕ} (hN : 10^6 ≤ N)
    (d : ScreenGrid.CheckedDesign (r.pairThousands*1000) r.retained r.correctionSize r.immediateCap r.thresholdMicros)
    (h : d.BelowMillionths r.upperMillionths) :
    batchMinimax N r.queries 2 (1/2) < (r.upperMillionths:ℝ)/10^6 := by
  obtain ⟨hn,_,hk,hk',_⟩ := checkedDesign_geometry hr
  exact (r.risk_le_of_checked_design hr hN d).trans_lt (d.riskBound_lt_millionths hk (by omega) h)

end BandTableRow

namespace FiniteScreenRow

def immediateCap (r : FiniteScreenRow) : ℕ := r.immediateThousandths*r.correctionSize/1000

def thresholdMicros (r : FiniteScreenRow) : ℕ := 10000*r.thresholdHundredths

theorem checkedDesign_geometry {r : FiniteScreenRow} (hr : r ∈ finiteScreenRows) :
    100 < r.pairs ∧ r.pairs ≤ 497000 ∧ 0 < r.retained ∧ r.retained ≤ 28 ∧
    100*(r.retained+4) ≤ r.pairs+1-r.retained ∧ 0 < r.correctionSize ∧ r.immediateCap ≤ r.correctionSize ∧
    1000*r.immediateCap=r.immediateThousandths*r.correctionSize := by
  have h : finiteScreenRows.all (fun r => decide
    (100 < r.pairs ∧ r.pairs ≤ 497000 ∧ 0 < r.retained ∧ r.retained ≤ 28 ∧
    100*(r.retained+4) ≤ r.pairs+1-r.retained ∧ 0 < r.correctionSize ∧ r.immediateCap ≤ r.correctionSize ∧
    1000*r.immediateCap=r.immediateThousandths*r.correctionSize)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem risk_upper_of_checked_design (r : FiniteScreenRow) (hr : r ∈ finiteScreenRows)
    {N : ℕ} (hN : r.reports ≤ N)
    (d : ScreenGrid.CheckedDesign r.pairs r.retained r.correctionSize r.immediateCap r.thresholdMicros) :
    batchMinimax N r.queries 2 (1/2) ≤ d.riskBound := by
  let c := r.readPlan hr hN
  obtain ⟨hn,hn',hk,hk',hS,hR,hB,hEq⟩ := checkedDesign_geometry hr
  have hα : (r.immediateCap:ℝ)/r.correctionSize=r.alpha := by
    have hR' : (r.correctionSize:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have he : (1000:ℝ)*r.immediateCap=(r.immediateThousandths:ℝ)*r.correctionSize := by exact_mod_cast hEq
    unfold alpha
    field_simp [hR']
    simpa only [mul_comm] using he
  have hC : c.threshold = ScreenGrid.micros r.thresholdMicros := by
    change (r.thresholdHundredths:ℝ)/100 = _
    simp [thresholdMicros,ScreenGrid.micros]
    ring
  have hQuota (μ : ℝ) (P : Measure ℝ) (hP : InBand μ (1/2) P) :
      (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
        ((r.immediateCap:ℝ)/c.correctionSize)) ≤ (1:ℝ)/10^10+2/10^8 := by
    change (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
      ((r.immediateCap:ℝ)/r.correctionSize)) ≤ _
    rw [hα]
    have hq := (r.quota_probabilities hr hN le_rfl hP).2.2.le
    exact hq.trans (by norm_num)
  exact c.screenedStrategy_risk_of_checked_design d hn hn' hk hk' hS hR hB hC hQuota

end FiniteScreenRow

theorem band_expanded_lower_of_certificates {N p q : ℕ} {panel : List BandTableRow}
    (hFits : ∀ r ∈ panel, bandExpandedQueries p q r.queries ≤ N)
    (hCert : ∀ r ∈ panel, QuadCheck.FixedBandExpandedCertificate p q r) :
    bandExpandedLowerRows N p q panel := by
  intro r hr
  rw [batch_fixed N _ (1/2)]
  exact (hCert r hr).lower (hFits r hr)

theorem band_equal_lower_of_certificates {N : ℕ} {panel : List BandTableRow}
    (hFits : ∀ r ∈ panel, r.queries ≤ N)
    (hCert : ∀ r ∈ panel, QuadCheck.FixedBandEqualCertificate r) :
    bandEqualLowerRows N panel := by
  intro r hr
  rw [batch_fixed N _ (1/2)]
  exact (hCert r hr).lower (hFits r hr)

end
end V8.RealModel
