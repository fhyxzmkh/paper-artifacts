import V8Math.ScreenLabelledRisk
import V8Math.ScreenMarkedGridCertified
import V8Math.ScreenFiniteQuota

open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem screenedStrategy_pointwise_grid {n b j : ℕ} (hn : 100 < n+2) (hpairs : c.pairs = n+2)
    (hpairs' : n+2 ≤ 497000) (p : Fin (n+1)) (hk : c.retained = p.val+1)
    (hk' : p.val+1 ≤ 28)
    (hSmall : ((p.val+1:ℕ):ℝ)/((n:ℝ)+3-(p.val+1:ℕ))*(1+4/((p.val+1:ℕ):ℝ)) ≤ 1/100)
    (hr : 0 < c.correctionSize) (hb : b ≤ c.correctionSize)
    (hj : c.threshold = ScreenGrid.micros j)
    {P : Measure ℝ} {μ : ℝ} (hP : InBand μ (1/2) P) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hQuota : (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure
      ((b:ℝ)/c.correctionSize)) ≤ (1:ℝ)/10^10+2/10^8)
    (rows : List ScreenGrid.CellEndpoint) (hlen : rows.length=ScreenGrid.rowsPerGrid)
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ}
    (hTail : ∀ x, (tail x).Holds (Q (ScreenGrid.micros x)))
    (hNodes : ∀ i ≤ 1000, nodes i = ScreenGrid.gainNode c.correctionSize b i)
    (hCert : ScreenGrid.checkCells tail nodes (n+2) c.correctionSize b j 0 rows = true)
    {prev : ScreenGrid.CellEndpoint} {dCap : ℕ}
    (hMeta : ScreenGrid.checkEndpointMeta dCap prev 0 rows = true)
    {cfg : ScreenGrid.GridCutBounds} {firstSuffix lastPrefix : ScreenGrid.MomentAccumulator}
    (hBlock : cfg.Block (n+2) (p.val+1) (ScreenGrid.fastRoundedRows (n+2) (p.val+1) 0 rows)
      ScreenGrid.MomentAccumulator.empty firstSuffix lastPrefix ScreenGrid.MomentAccumulator.empty)
    (hBase : 0 ≤ cfg.lowMean) (hV : 0 ≤ cfg.variance) (hF : 0 ≤ cfg.raised) (hG : 0 ≤ cfg.modified) :
    (c.screenedStrategy ((b:ℝ)/c.correctionSize)).loss μ P <
      (cfg.envelope (n+2) (p.val+1):ℝ)/(100*ScreenGrid.roundedEnvelopeDenominator (n+2) (p.val+1))+
        (101/100)*((dCap:ℝ)/ScreenGrid.widthPenaltyDenominator)/(p.val+1:ℕ)+1/10^7 := by
  let _ := hP.1
  let α := (b:ℝ)/c.correctionSize
  let Y := Ranks.centeredLaw P μ
  let Y' := Y.map fun x : ℝ => -x
  let θ := ScreenGrid.gridMaximum (n+2)
  let k := p.val+1
  have hY : InBand 0 (1/2) Y := Ranks.centeredLaw_band hP
  have hY' : InBand 0 (1/2) Y' := by simpa only [neg_zero] using hY.reflect
  have _ := hY.1
  have hk₀ : 0 < c.retained := by rw [hk]; exact Nat.succ_pos _
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one (by exact_mod_cast hr)).2 (by exact_mod_cast hb)⟩
  have hC : 0 ≤ c.threshold := by rw [hj]; unfold ScreenGrid.micros; positivity
  have hNN : 100 ≤ c.pairs := by omega
  have hBig : 28 ≤ c.pairs+c.pairs := by omega
  have hKn : 2*k ≤ n+2 := by unfold k; omega
  let i : Fin ScreenGrid.rowsPerGrid := ⟨ScreenGrid.rowsPerGrid-1,by decide⟩
  let row := ScreenGrid.listGridData rows hlen i
  have hRow : row.CertifiedBy tail nodes (n+2) c.correctionSize b j (ScreenGrid.rowsPerGrid-1) := by
    simpa only [row,i,ScreenGrid.listGridData,Fin.val_cast,Nat.zero_add] using
      ScreenGrid.checkCells_sound hCert (Fin.cast hlen.symm i)
  have hLo : row.lower < 8000000 := (ScreenGrid.checkEndpointMeta_sound hMeta).2 (Fin.cast hlen.symm i) |>.1
  have hLast (W : Measure ℝ) (hW : InBand 0 (1/2) W) :
      100/(c.pairs:ℝ) ≤ (ScreenGrid.markMarginal W (c.correctionSize-1) α c.threshold 8).real (Ioi 0) := by
    rw [hpairs,hj]
    exact ScreenGrid.marked_tailZero_of_lastCell hW (by omega) hr hb hTail hNodes hLo hRow
  have hExceptional := c.rawMarkedExceptional_probability α hP hNN (hk ▸ hk') (hLast Y hY) (hLast Y' hY')
  have hScreen := c.screenedStrategy_loss_le_labelled α μ hμ hBig P
  have hReorder := preserved_integral (c.rawMarkReorder_law P) (c.rawLabelledLoss_meas α μ)
  have hMarked := c.rawLabelledRisk_le_marked P hα hμ hC hr hk₀
  have hMoment := ScreenGrid.marked_rank_trimmed_bound (n:=n) (k:=k) (r:=c.correctionSize) (show 100 ≤ n+2 by omega)
    (Nat.succ_pos _) hk' hKn Y α c.threshold
  let f := ScreenGrid.truncatedQuantile (ScreenGrid.markMarginal Y (c.correctionSize-1) α c.threshold 8) 8 θ
  let g := ScreenGrid.truncatedQuantile (ScreenGrid.markMarginal Y' (c.correctionSize-1) α c.threshold 8) 8 θ
  have hRisk := ScreenGrid.marked_grid_of_checked_blocks hY hn p hSmall hr hb
    rows hlen hTail hNodes hCert hMeta hBlock hBase hV hF hG
  dsimp only at hScreen hMoment hRisk
  change (∫ w, c.rawLabelledLoss α μ w ∂c.rawMarkedSourceLaw P) =
    ∫ z, c.tallyLoss μ (c.labelledTallyData α z) ∂(c.screenSeed.law.prod (c.pairReportLaw P)).prod
      (copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs)) at hReorder
  rw [← hReorder] at hScreen
  have hBound :
      (∫ z, c.markedLoss z ∂copies (ScreenGrid.markedRankInput Y c.correctionSize α c.threshold 8) c.pairs) ≤
      ScreenGrid.pairRankRisk (n+2) k ((k:ℝ)/(n+3-k)) f g+32*exp (-36) := by
    unfold markedLoss
    rw [hk]
    let Z := ScreenGrid.markedRankInput Y c.correctionSize α c.threshold 8
    change (∫ z : Fin c.pairs → ℝ×ℝ, ((Ranks.average k (Ranks.negClip 8) (Ranks.firstOf z)-
      Ranks.average k (Ranks.negClip 8) (Ranks.secondOf z))/2)^2 ∂copies Z c.pairs) ≤ _
    rw [hpairs]
    exact hMoment
  have hGrid : ScreenGrid.pairRankRisk (n+2) k ((k:ℝ)/(n+3-k)) f g ≤
      (cfg.envelope (n+2) (p.val+1):ℝ)/(100*ScreenGrid.roundedEnvelopeDenominator (n+2) (p.val+1))+
        (101/100)*((dCap:ℝ)/ScreenGrid.widthPenaltyDenominator)/(p.val+1:ℕ) := by
    simpa only [f,g,θ,Y',hj,α,k] using hRisk
  have hQuota' : (c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure α) ≤
      (1:ℝ)/10^10+2/10^8 := hQuota
  have hTailNum := ScreenGrid.Gaussian_extreme_exception hpairs'
  rw [← hpairs] at hTailNum
  have hFee := ScreenGrid.screen_four_and_trim_exception
  linarith only [hScreen,hMarked,hBound,hGrid,hQuota',hExceptional,hTailNum,hFee]

end
end V8.RealModel.ScreenReadPlan