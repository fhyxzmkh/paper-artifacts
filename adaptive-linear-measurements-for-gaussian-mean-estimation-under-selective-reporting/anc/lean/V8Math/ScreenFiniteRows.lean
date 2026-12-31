import V8Math.ScreenOpeningTable
import V8Math.ScreenRecordedQuota

open MeasureTheory Set
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 740000

namespace V8.RealModel
noncomputable section

/-- Exact input units for the five protocols in Appendix F.2. -/
structure FiniteScreenRow where
  queries : ℕ
  pairs : ℕ
  retained : ℕ
  thresholdHundredths : ℕ
  correctionSize : ℕ
  immediateThousandths : ℕ
  openingHundredThousandths : ℕ
  tiltTenThousandths : ℕ
  reports : ℕ
  deriving DecidableEq

def finiteScreenRows : List FiniteScreenRow := [
  ⟨12000, 7786, 15, 135, 30, 900, 45410, 490, 16384⟩,
  ⟨20000, 13190, 17, 135, 40, 925, 45410, 400, 27472⟩,
  ⟨50000, 35400, 20, 160, 50, 920, 37850, 290, 72172⟩,
  ⟨100000, 74000, 22, 180, 100, 920, 31890, 140, 150772⟩,
  ⟨600000, 488000, 28, 220, 200, 920, 21080, 70, 981572⟩]

namespace FiniteScreenRow

def threshold (r : FiniteScreenRow) : ℝ := (r.thresholdHundredths:ℝ)/100
def alpha (r : FiniteScreenRow) : ℝ := (r.immediateThousandths:ℝ)/1000
def pStar (r : FiniteScreenRow) : ℝ := (r.openingHundredThousandths:ℝ)/100000
def tilt (r : FiniteScreenRow) : ℝ := 1+(r.tiltTenThousandths:ℝ)/10000

theorem geometry {r : FiniteScreenRow} (hr : r ∈ finiteScreenRows) :
    r.pairs ≤ r.queries ∧ 2*r.pairs+28*(r.correctionSize-1) = r.reports ∧
      1 < r.correctionSize ∧ r.immediateThousandths ≤ 1000 ∧
      r.retained ≤ 28 ∧ 2*r.retained+28 ≤ r.pairs+r.pairs := by
  have h : finiteScreenRows.all (fun r => decide
    (r.pairs ≤ r.queries ∧ 2*r.pairs+28*(r.correctionSize-1) = r.reports ∧
      1 < r.correctionSize ∧ r.immediateThousandths ≤ 1000 ∧
      r.retained ≤ 28 ∧ 2*r.retained+28 ≤ r.pairs+r.pairs)) = true := by decide +kernel
  exact (List.all_eq_true.mp h r hr |> of_decide_eq_true)

theorem opening_probability {r : FiniteScreenRow} (hr : r ∈ finiteScreenRows)
    {μ ε : ℝ} (he : ε ≤ 1/2) {P : Measure ℝ} (hp : InBand μ ε P) :
    WorstOpening.openingProbability r.threshold P < r.pStar := by
  obtain ⟨h135,h160,h180,h220⟩ := ScreenGrid.opening_reference_bounds he hp
  simp only [finiteScreenRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · norm_num [threshold,pStar] at h135 ⊢
    exact h135
  · norm_num [threshold,pStar] at h135 ⊢
    exact h135
  · norm_num [threshold,pStar] at h160 ⊢
    exact h160
  · norm_num [threshold,pStar] at h180 ⊢
    exact h180
  · norm_num [threshold,pStar] at h220 ⊢
    exact h220

/-- The actual appendix design on any sample at least as large as the stated threshold. -/
def readPlan (r : FiniteScreenRow) (hr : r ∈ finiteScreenRows) {N : ℕ}
    (hN : r.reports ≤ N) : ScreenReadPlan N r.queries where
  pairs := r.pairs
  retained := r.retained
  correctionSize := r.correctionSize
  threshold := r.threshold
  pairs_fit := (geometry hr).1
  reports_fit := (geometry hr).2.1.symm ▸ hN

theorem readPlan_fits (r : FiniteScreenRow) (hr : r ∈ finiteScreenRows) {N : ℕ}
    (hN : r.reports ≤ N) : ((r.readPlan hr hN).screenedStrategy r.alpha).Fits 2 :=
  (r.readPlan hr hN).screenedStrategy_fits r.alpha

end FiniteScreenRow

namespace BandTableRow

theorem screen_geometry {r : BandTableRow} (hr : r ∈ bandPanelA ++ bandPanelB) :
    r.pairThousands*1000 ≤ r.queries ∧ 2*(r.pairThousands*1000)+28*(r.correctionSize-1) ≤ 999572 := by
  have h : (bandPanelA ++ bandPanelB).all (fun r => decide
      (r.pairThousands*1000 ≤ r.queries ∧ 2*(r.pairThousands*1000)+28*(r.correctionSize-1) ≤ 999572)) = true := by
    decide +kernel
  exact (List.all_eq_true.mp h r hr |> of_decide_eq_true)

/-- The screened design constructed directly from the integer columns of Table 1. -/
def screenReadPlan (r : BandTableRow) (hr : r ∈ bandPanelA ++ bandPanelB) {N : ℕ}
    (hN : 999572 ≤ N) : ScreenReadPlan N r.queries where
  pairs := r.pairThousands*1000
  retained := r.retained
  correctionSize := r.correctionSize
  threshold := (r.thresholdHundredths:ℝ)/100
  pairs_fit := (screen_geometry hr).1
  reports_fit := (screen_geometry hr).2.trans hN

theorem screenReadPlan_fits (r : BandTableRow) (hr : r ∈ bandPanelA ++ bandPanelB) {N : ℕ}
    (hN : 10^6 ≤ N) : ((r.screenReadPlan hr (N := N) (by omega)).screenedStrategy (23/25)).Fits 2 :=
  (r.screenReadPlan hr (N := N) (by omega)).screenedStrategy_fits (23/25)

theorem screenReadPlan_quota (r : BandTableRow) (hr : r ∈ bandPanelA ++ bandPanelB) {N : ℕ}
    (hN : 10^6 ≤ N) {μ ε : ℝ} (he : ε ≤ 1/2) {P : Measure ℝ} (hp : InBand μ ε P) :
    let c := r.screenReadPlan hr (N := N) (by omega)
    (c.screenSeed.law.prod (copies P N)).real c.recordedQuotaFailure <
      (1:ℝ)/10^10+1/50000000 := by
  let c := r.screenReadPlan hr (N := N) (by omega)
  exact c.paper_recorded_quota_failure hr rfl rfl rfl rfl rfl he hp

end BandTableRow
end
end V8.RealModel
