import V8Math.ScreenRealRisk
import V8Math.BatchMinimax

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace V8.RealModel
noncomputable section

namespace ScreenGrid

structure CheckedDesign (n k r cap threshold : ℕ) where
  rows : List CellEndpoint
  length_eq : rows.length = rowsPerGrid
  tail : ℤ → QuadCheck.Box
  tail_proof : ∀ x, (tail x).Holds (Q (micros x))
  nodes : ℕ → ℕ
  nodes_proof : ∀ i ≤ 1000, nodes i = gainNode r cap i
  cells_proof : checkCells tail nodes n r cap threshold 0 rows = true
  initialEndpoint : CellEndpoint
  widthPenalty : ℕ
  widths_proof : checkEndpointMeta widthPenalty initialEndpoint 0 rows = true
  config : GridCutBounds
  initialSuffix : MomentAccumulator
  finalPrefix : MomentAccumulator
  moments_proof : config.Block n k (fastRoundedRows n k 0 rows)
    MomentAccumulator.empty initialSuffix finalPrefix MomentAccumulator.empty
  base_nonneg : 0 ≤ config.lowMean
  variance_nonneg : 0 ≤ config.variance
  raised_nonneg : 0 ≤ config.raised
  modified_nonneg : 0 ≤ config.modified

namespace CheckedDesign
variable {n k r cap threshold : ℕ} (d : CheckedDesign n k r cap threshold)

def riskBound : ℝ :=
  (d.config.envelope n k:ℝ)/(100*roundedEnvelopeDenominator n k)+
    (101/100)*((d.widthPenalty:ℝ)/widthPenaltyDenominator)/k+1/10^7

def BelowMillionths (u : ℕ) : Prop :=
  let A := (100*roundedEnvelopeDenominator n k:ℕ)
  let B := (100*widthPenaltyDenominator*k:ℕ)
  let X := d.config.envelope n k
  let D := (101*d.widthPenalty:ℕ)
  X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*u:ℤ)*A*B

instance (u : ℕ) : Decidable (d.BelowMillionths u) := by unfold BelowMillionths; infer_instance

theorem riskBound_lt_millionths {u : ℕ} (hk : 0 < k) (hkn : k ≤ n) (h : d.BelowMillionths u) :
    d.riskBound < (u:ℝ)/10^6 := by
  let A := 100*roundedEnvelopeDenominator n k
  let B := 100*widthPenaltyDenominator*k
  let X := d.config.envelope n k
  let D := 101*d.widthPenalty
  have hA : 0 < A := by
    have hPos : 0 < n+1-k := by omega
    have hGrid : 0 < gridDenominator := by decide
    have hScale : 0 < momentScale := by decide
    unfold A roundedEnvelopeDenominator roundedMeanDenominator
    positivity
  have hB : 0 < B := by
    have hW : 0 < widthPenaltyDenominator := by decide
    unfold B
    positivity
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hRA : (100:ℝ)*roundedEnvelopeDenominator n k = A := by exact_mod_cast (rfl : 100*roundedEnvelopeDenominator n k = A)
  have hRB : (100:ℝ)*widthPenaltyDenominator*k = B := by exact_mod_cast (rfl : 100*widthPenaltyDenominator*k = B)
  have hW' : (widthPenaltyDenominator:ℝ) ≠ 0 := by exact_mod_cast (show widthPenaltyDenominator ≠ 0 by decide)
  have hD : (D:ℝ)=101*(d.widthPenalty:ℝ) := by simp [D]
  have hs : (101/100:ℝ)*((d.widthPenalty:ℝ)/widthPenaltyDenominator)/k = (D:ℝ)/B := by
    rw [hD,← hRB]
    field_simp [hW',hK]
  change (X:ℝ)/(100*roundedEnvelopeDenominator n k)+_+1/10^7 < _
  rw [hRA,hs]
  have hI : (X:ℝ)*(B:ℝ)*10^7+(D:ℝ)*(A:ℝ)*10^7+(A:ℝ)*(B:ℝ) < (10*(u:ℝ))*(A:ℝ)*(B:ℝ) := by
    exact_mod_cast h
  field_simp [hA'.ne',hB'.ne']
  linarith only [hI]

end CheckedDesign

end ScreenGrid

namespace ScreenReadPlan
variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem screenedStrategy_risk_of_checked_design {b a : ℕ}
    (d : ScreenGrid.CheckedDesign c.pairs c.retained c.correctionSize b a)
    (hn : 100 < c.pairs) (hn' : c.pairs ≤ 497000)
    (hk : 0 < c.retained) (hk' : c.retained ≤ 28)
    (hSmall : 100*(c.retained+4) ≤ c.pairs+1-c.retained)
    (hr : 0 < c.correctionSize) (hb : b ≤ c.correctionSize) (hc : c.threshold=ScreenGrid.micros a)
    (hQuota : ∀ μ P, InBand μ (1/2) P →
      (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
        ((b:ℝ)/c.correctionSize)) ≤ (1:ℝ)/10^10+2/10^8) :
    batchMinimax N m 2 (1/2) ≤ d.riskBound := by
  let n := c.pairs-2
  have hN : c.pairs=n+2 := by unfold n; omega
  let p : Fin (n+1) := ⟨c.retained-1,by omega⟩
  have hK : c.retained=p.val+1 := by dsimp [p]; omega
  have hKN : c.retained ≤ c.pairs+1 := by omega
  have hK' : 0 < (c.retained:ℝ) := by exact_mod_cast hk
  have hKN' : (c.retained:ℝ) < (n:ℝ)+3 := by
    have h : c.retained < n+3 := by omega
    exact_mod_cast h
  have hS : ((p.val+1:ℕ):ℝ)/((n:ℝ)+3-(p.val+1:ℕ))*(1+4/((p.val+1:ℕ):ℝ)) ≤ 1/100 := by
    simp only [← hK]
    have h : (100:ℝ)*(c.retained+4) ≤ (n:ℝ)+3-c.retained := by
      have h1 := hSmall
      rw [hN] at h1
      have hs : 100*(c.retained+4)+c.retained ≤ n+3 := by omega
      have hs' : (100:ℝ)*(c.retained+4)+c.retained ≤ (n:ℝ)+3 := by exact_mod_cast hs
      linarith only [hs']
    field_simp [hK'.ne',sub_pos.mpr hKN']
    nlinarith only [h,mul_le_mul_of_nonneg_left h hK'.le]
  apply (batch_le (c.screenedStrategy_fits ((b:ℝ)/c.correctionSize)) _).trans
  apply (c.screenedStrategy _).risk_le (by norm_num)
  intro μ hμ P hP
  have hCert : ScreenGrid.checkCells d.tail d.nodes (n+2) c.correctionSize b a 0 d.rows = true := by
    rw [← hN]
    exact d.cells_proof
  have hBlock : d.config.Block (n+2) (p.val+1)
      (ScreenGrid.fastRoundedRows (n+2) (p.val+1) 0 d.rows) ScreenGrid.MomentAccumulator.empty
        d.initialSuffix d.finalPrefix ScreenGrid.MomentAccumulator.empty := by
    rw [← hN,← hK]
    exact d.moments_proof
  have h := c.screenedStrategy_pointwise_grid (by omega) hN (by omega) p hK (by omega) hS hr hb hc
    hP hμ (hQuota μ P hP) d.rows d.length_eq d.tail_proof d.nodes_proof hCert d.widths_proof hBlock
    d.base_nonneg d.variance_nonneg d.raised_nonneg d.modified_nonneg
  simpa only [← hN,← hK,ScreenGrid.CheckedDesign.riskBound] using h.le

end ScreenReadPlan

end
end V8.RealModel