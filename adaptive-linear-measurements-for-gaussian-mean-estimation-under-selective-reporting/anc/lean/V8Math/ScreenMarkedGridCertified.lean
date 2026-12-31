import V8Math.ScreenGridData
import V8Math.ScreenMarkedTailZero

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenGrid
noncomputable section

def listGridData {m : ℕ} (rows : List CellEndpoint) (hlen : rows.length=m) (i : Fin m) :
    CellEndpoint := rows.get (Fin.cast hlen.symm i)

theorem listGridData_round {m N k i : ℕ} {rows : List CellEndpoint} (hlen : rows.length=m) :
    roundedGridRows N k i (listGridData rows hlen) = fastRoundedRows N k i rows := by
  subst m
  exact (fastRoundedRows_eq _ _ _).symm

theorem marked_grid_of_checked_blocks {P : Measure ℝ} (hP : InBand 0 (1/2) P) {n : ℕ}
    (hn : 100 < n+2) (p : Fin (n+1))
    (hSmall : ((p.val+1:ℕ):ℝ)/((n:ℝ)+3-(p.val+1:ℕ))*(1+4/((p.val+1:ℕ):ℝ)) ≤ 1/100)
    {r cap c dCap : ℕ} (hR : 0 < r) (hCap : cap ≤ r)
    (rows : List CellEndpoint) (hlen : rows.length=rowsPerGrid)
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ}
    (hTail : ∀ x, (tail x).Holds (Q (micros x)))
    (hNodes : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hCert : checkCells tail nodes (n+2) r cap c 0 rows = true)
    {prev : CellEndpoint}
    (hMeta : checkEndpointMeta dCap prev 0 rows = true)
    {cfg : GridCutBounds} {firstSuffix lastPrefix : MomentAccumulator}
    (hBlock : cfg.Block (n+2) (p.val+1) (fastRoundedRows (n+2) (p.val+1) 0 rows)
      MomentAccumulator.empty firstSuffix lastPrefix MomentAccumulator.empty)
    (hBase : 0 ≤ cfg.lowMean) (hV : 0 ≤ cfg.variance) (hF : 0 ≤ cfg.raised) (hG : 0 ≤ cfg.modified) :
    let N := n+2
    let k := p.val+1
    let θ := gridMaximum N
    let f := truncatedQuantile (markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    let g := truncatedQuantile (markMarginal (P.map (fun x => -x)) (r-1) ((cap:ℝ)/r) (micros c) 8) 8 θ
    pairRankRisk N k ((k:ℝ)/(n+3-k)) f g ≤
      (cfg.envelope N k:ℝ)/(100*roundedEnvelopeDenominator N k)+
        (101/100)*((dCap:ℝ)/widthPenaltyDenominator)/k := by
  let N := n+2
  let k := p.val+1
  let data := listGridData rows hlen
  have hc (i : Fin rowsPerGrid) : (data i).CertifiedBy tail nodes N r cap c i.val := by
    simpa only [data,listGridData,Fin.val_cast,Nat.zero_add] using checkCells_sound hCert (Fin.cast hlen.symm i)
  have hm (i : Fin rowsPerGrid) : (data i).lower < 8000000 ∧ widthPenaltyNumerator (data i) i.val ≤ dCap := by
    simpa only [data,listGridData,Fin.val_cast,Nat.zero_add] using
      (checkEndpointMeta_sound hMeta).2 (Fin.cast hlen.symm i)
  have hOrder := endpoint_meta_antitone hMeta
  have hLow : Antitone (fun j => (data j).lower) := by
    intro i j hij
    exact hOrder.1 hij
  have hHigh : Antitone (fun j => (data j).upper) := by
    intro i j hij
    exact hOrder.2 hij
  have hCuts (a : MomentAccumulator) (ha : a ∈ roundedGridCuts N k data) : cfg.lowMean ≤ a.mean := by
    unfold roundedGridCuts at ha
    rw [listGridData_round hlen] at ha
    exact (hBlock.cuts a ha).1
  have hRisk := marked_trimmed_grid_upper hP hn p hSmall hR hCap data hTail hNodes hc hLow hHigh
    (fun i => (hm i).1) dCap (fun i => (hm i).2) cfg.lowMean hBase hCuts
  have hInt : gridEnvelopeNumerator N k cfg.lowMean (roundedGridCuts N k data) ≤ cfg.envelope N k := by
    unfold roundedGridCuts
    rw [listGridData_round hlen]
    exact GridCutBounds.envelope_ge hBlock hV hF hG
  exact hRisk.trans (add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hInt) (by positivity)) le_rfl)

end
end V8.RealModel.ScreenGrid