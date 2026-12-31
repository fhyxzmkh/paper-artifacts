import V8Math.ScreenCertifiedDesign
import V8Math.ScreenNumericBlock

set_option autoImplicit false
namespace V8.RealModel.ScreenGrid

def GridCertificateBlock.toCheckedDesign {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (h : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid)
    (haPrefix : a.highPrefix = MomentAccumulator.empty)
    (hbSuffix : b.lowSuffix = MomentAccumulator.empty)
    (hTail : ∀ x, (cfg.tail x).Holds (Q (micros x)))
    (hGain : ∀ i ≤ 1000, cfg.gain i = gainNode cfg.correctionSize cfg.immediateCap i)
    (hBase : 0 ≤ cfg.cutBounds.lowMean) (hVariance : 0 ≤ cfg.cutBounds.variance)
    (hRaised : 0 ≤ cfg.cutBounds.raised) (hModified : 0 ≤ cfg.cutBounds.modified) :
    CheckedDesign cfg.n cfg.k cfg.correctionSize cfg.immediateCap cfg.threshold where
  rows := rows
  length_eq := by simpa only [ha, hb, Nat.zero_add] using h.length_eq
  tail := cfg.tail
  tail_proof := hTail
  nodes := cfg.gain
  nodes_proof := hGain
  cells_proof := by simpa only [ha] using h.quantiles
  initialEndpoint := a.preceding
  widthPenalty := cfg.widthCap
  widths_proof := by simpa only [ha] using h.metadata
  config := cfg.cutBounds
  initialSuffix := a.lowSuffix
  finalPrefix := b.highPrefix
  moments_proof := by simpa only [ha, haPrefix, hbSuffix] using h.moments
  base_nonneg := hBase
  variance_nonneg := hVariance
  raised_nonneg := hRaised
  modified_nonneg := hModified

end V8.RealModel.ScreenGrid
