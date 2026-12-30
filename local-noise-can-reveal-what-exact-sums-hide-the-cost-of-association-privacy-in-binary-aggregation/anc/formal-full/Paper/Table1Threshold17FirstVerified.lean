import Paper.Table1AccuracyBound
import Paper.Table1ThresholdLower
import Paper.Table1AliasThreshold17First
import Paper.Table1AliasWeightBridge

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Paper

theorem table1Threshold17Budget1_accuracy
    {V W : Finset (Fin 17)} (hV : V.card = 9) (hW : W.card = 8)
    (hd : Disjoint V W) (hc : V ∪ W = Finset.univ) :
    originalTable1Accuracy (integerThresholdMask 17 (Real.exp 1)
      (Real.one_le_exp_iff.2 (by norm_num)) 10) 500 V W ∈ Set.Ioo (50715/10^5) (50725/10^5) := by
  let d := table1Threshold17Budget1Input
  let q := integerThresholdMask 17 (Real.exp 1) (Real.one_le_exp_iff.2 (by norm_num)) 10
  let f := table1ThresholdDensity 17 (Real.exp 1) 10
  have hf : ∀ u, q.density u = f (layerIndex u) := table1ThresholdDensity_eq _ _
  have hL : 1 ≤ d.lowerRatio := by norm_num [d,table1Threshold17Budget1Input,Table1ThresholdWeights.lowerRatio]
  have hLo : d.lowerRatio ≤ Real.exp 1 := table1_exp_one_interval.1
  have hHi : Real.exp 1 ≤ d.upperRatio := table1_exp_one_interval.2
  have hBase : ∀ z : Table1BlockCounts 9 8,
      (d.lowerWord 55 9 8 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤ table1BlockWeight 17 9 8 f z := by
    exact table1ThresholdLowerWord_le d (by decide) (by decide) (by decide) hL hLo hHi 55
  have hLower : ∀ z : Table1BlockCounts V.card W.card,
      (d.lowerWord 55 9 8 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤ table1BlockWeight 17 V.card W.card f z := by
    have h (a b : ℕ) (ha : a=9) (hb : b=8) : ∀ z : Table1BlockCounts a b,
        (d.lowerWord 55 9 8 z.1.val z.2.val : ℝ)/(2 : ℝ)^55 ≤ table1BlockWeight 17 a b f z := by
      subst a
      subst b
      exact hBase
    exact h V.card W.card hV hW
  have hPos : ∀ z, 0 ≤ table1BlockWeight 17 9 8 f z := by
    have h (a b : ℕ) (ha : V.card=a) (hb : W.card=b) :
        ∀ z, 0 ≤ table1BlockWeight 17 a b f z := by
      subst a
      subst b
      exact table1BlockWeight_nonneg q f hf hd hc
    exact h 9 8 hV hW
  have hUpper (z : Table1BlockCounts 9 8) :
      table1BlockWeight 17 9 8 f z ≤ d.aliasUpperMass 9 8 z.1.val z.2.val := by
    exact table1ThresholdBlockWeight_le_aliasUpperMass d (by decide) (by decide) (by decide) hL hLo hHi z
  have hAlias := table1Threshold17Budget1_aliasBound _ hPos hUpper
  have hAliasGeneral (a b : ℕ) (ha : a=9) (hb : b=8) :
      let w := table1BlockWeight 17 a b f
      table1ChernoffBound w (fun z => z.1.val) (55621/50000) 500 256 +
        table1ChernoffBound w (fun z => z.2.val) (112681/100000) 500 256 ≤ (135233699/10^14 : ℝ) := by
    subst a
    subst b
    exact hAlias
  let observation (a b : ℕ) : ℕ × ℕ :=
    let z := packedTable1Power 512 513 55 57 1000
      (packedBlockRow 512 513 112 a b (d.lowerWord 55 9 8) false)
      (packedBlockRow 512 513 112 a b (d.lowerWord 55 9 8) true)
    (z%(2^112-1),packedBlockScoreNumerator 512 513 112 z)
  have hDatum : observation 9 8 = (36028797017075310,35510698075472356) :=
    table1Threshold17Budget1_packedData
  have hData := (congrArg₂ observation hV hW).trans hDatum
  have h := table1Accuracy_packed (P := 512) (p := 55) (l := 57) (n := 1000)
    (H := 256) (mass := 36028797017075310) (dot := 35510698075472356)
    q f hf hd hc (by decide) (by decide) (r₁ := 55621/50000) (r₂ := 112681/100000)
    (τ := 135233699/10^14) (by norm_num) (by norm_num) (d.lowerWord 55 9 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hLower
    hData
    (hAliasGeneral V.card W.card hV hW)
  let lo : ℝ := 35510698075472356/(2*(2 : ℝ)^55)
  let hi : ℝ := lo+(1-36028797017075310/(2 : ℝ)^55)
  have hLoRound : (50715/10^5 : ℝ) < max lo (1-hi)-135233699/10^14 := by
    norm_num [lo,hi,max_def]
  have hHiRound : max hi (1-lo)+135233699/10^14 < (50725/10^5 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hleft : max lo (1-hi)-135233699/10^14 ≤ originalTable1Accuracy q (1000/2) V W := h.1
  have hright : originalTable1Accuracy q (1000/2) V W ≤ max hi (1-lo)+135233699/10^14 := h.2
  have hRound (a : ℝ) (ha : max lo (1-hi)-135233699/10^14 ≤ a)
      (hb : a ≤ max hi (1-lo)+135233699/10^14) : a ∈ Set.Ioo (50715/10^5) (50725/10^5) :=
    Set.mem_Ioo.2 ⟨lt_of_lt_of_le hLoRound ha, lt_of_le_of_lt hb hHiRound⟩
  have hInterval := hRound (originalTable1Accuracy q (1000/2) V W) hleft hright
  have hSamples : (1000 : ℕ)/2 = 500 := by decide
  have hSame := congrArg (fun m => originalTable1Accuracy q m V W ∈ Set.Ioo (50715/10^5) (50725/10^5)) hSamples
  change originalTable1Accuracy q 500 V W ∈ Set.Ioo (50715/10^5) (50725/10^5)
  exact Eq.mp hSame hInterval

end Paper

