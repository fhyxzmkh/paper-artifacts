import V8Math.ScreenGridData

set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace V8.RealModel.ScreenGrid

structure ScreenGridParameters where
  n : ℕ
  k : ℕ
  correctionSize : ℕ
  immediateCap : ℕ
  threshold : ℕ
  widthCap : ℕ
  cutBounds : GridCutBounds
  tail : ℤ → QuadCheck.Box
  gain : ℕ → ℕ

structure GridBoundary where
  position : ℕ
  preceding : CellEndpoint
  highPrefix : MomentAccumulator
  lowSuffix : MomentAccumulator

structure GridCertificateBlock (cfg : ScreenGridParameters) (a b : GridBoundary)
    (rows : List CellEndpoint) : Prop where
  length_eq : a.position+rows.length=b.position
  last_eq : lastEndpoint a.preceding rows=b.preceding
  quantiles : checkCells cfg.tail cfg.gain cfg.n cfg.correctionSize cfg.immediateCap
    cfg.threshold a.position rows=true
  metadata : checkEndpointMeta cfg.widthCap a.preceding a.position rows=true
  moments : cfg.cutBounds.Block cfg.n cfg.k (fastRoundedRows cfg.n cfg.k a.position rows)
    a.highPrefix a.lowSuffix b.highPrefix b.lowSuffix

theorem GridCertificateBlock.append {cfg : ScreenGridParameters} {a b c : GridBoundary}
    {xs ys : List CellEndpoint} (hx : GridCertificateBlock cfg a b xs)
    (hy : GridCertificateBlock cfg b c ys) : GridCertificateBlock cfg a c (xs++ys) := by
  constructor
  · rw [List.length_append,← Nat.add_assoc,hx.length_eq,hy.length_eq]
  · rw [lastEndpoint_append,hx.last_eq,hy.last_eq]
  · exact checkCells_append hx.quantiles (by rw [hx.length_eq]; exact hy.quantiles)
  · exact checkEndpointMeta_append hx.metadata (by rw [hx.length_eq,hx.last_eq]; exact hy.metadata)
  · rw [fastRoundedRows_append,hx.length_eq]
    exact hx.moments.append hy.moments

end V8.RealModel.ScreenGrid

