import V8Math.ScreenGridExactCut
import V8Math.ScreenRoundedEnvelope

open Set
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel.ScreenGrid

def roundedGridRows {m : ℕ} (N k start : ℕ) (data : Fin m → CellEndpoint) : List RoundedGridCell :=
  List.ofFn fun j => roundedGridCell N k (start+j.val) (data j)

theorem roundedGridRows_succ {m : ℕ} (N k start : ℕ) (data : Fin (m+1) → CellEndpoint) :
    roundedGridRows N k start data = roundedGridCell N k start (data 0) ::
      roundedGridRows N k (start+1) (fun i => data i.succ) := by
  unfold roundedGridRows
  rw [List.ofFn_succ]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  rw [show start+(j.val+1)=start+1+j.val by omega]

theorem actualGridCutValues_zero_succ {m : ℕ} (data : Fin (m+1) → CellEndpoint) :
    actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) 0 =
      (data 0).lower :: actualGridCutValues (fun j : Fin m => (data j.succ).lower)
        (fun j : Fin m => (data j.succ).upper) 0 := by
  simp [actualGridCutValues,List.ofFn_succ]

theorem actualGridCutValues_succ_succ {m c : ℕ} (data : Fin (m+1) → CellEndpoint) :
    actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) (c+1) =
      (data 0).upper :: actualGridCutValues (fun j : Fin m => (data j.succ).lower)
        (fun j : Fin m => (data j.succ).upper) c := by
  simp [actualGridCutValues,List.ofFn_succ]

theorem lowAggregate_encloses_actual {n k m start : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hB : cellMassNumerator (start+m) < cellMassDenominator (n+1))
    (data : Fin m → CellEndpoint) :
    (lowAggregate (roundedGridRows (n+1) k start data)).Encloses
      (actualGridAggregate (n+1) k start
        (actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) 0)) := by
  induction m generalizing start with
  | zero => exact MomentAccumulator.encloses_empty
  | succ m ih =>
    rw [roundedGridRows_succ,actualGridCutValues_zero_succ,lowAggregate,actualGridAggregate]
    have hs : start+1+m = start+(m+1) := by omega
    have hU := (cellMassNumerator_mono (show start+1 ≤ start+(m+1) by omega)).trans_lt hB
    exact (roundedGridCell_encloses hk hkn hU (data 0) (data 0).lower).merge
      (ih (by rwa [hs]) (fun j => data j.succ))

theorem explicitCuts_encloses_actual {n k m start c : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hB : cellMassNumerator (start+m) < cellMassDenominator (n+1)) (hc : c ≤ m)
    (data : Fin m → CellEndpoint) {a : MomentAccumulator} {x : RealMoments} (ha : a.Encloses x) :
    ∃ b ∈ explicitCuts a (roundedGridRows (n+1) k start data),
      b.Encloses (x.merge (actualGridAggregate (n+1) k start
        (actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) c))) := by
  induction m generalizing start c a x with
  | zero =>
    have hc' : c = 0 := by omega
    subst c
    change ∃ b ∈ [a], b.Encloses (x.merge RealMoments.empty)
    rw [RealMoments.merge_empty]
    exact ⟨a,by simp,ha⟩
  | succ m ih =>
    cases c with
    | zero =>
      refine ⟨a.merge (lowAggregate (roundedGridRows (n+1) k start data)),?_,
        ha.merge (lowAggregate_encloses_actual hk hkn hB data)⟩
      rw [roundedGridRows_succ,explicitCuts]
      exact List.mem_cons_self
    | succ c =>
      have hs : start+1+m = start+(m+1) := by omega
      have hU := (cellMassNumerator_mono (show start+1 ≤ start+(m+1) by omega)).trans_lt hB
      obtain ⟨b,hb,h⟩ := ih (by rwa [hs]) (Nat.le_of_succ_le_succ hc) (fun j => data j.succ)
        (ha.merge (roundedGridCell_encloses hk hkn hU (data 0) (data 0).upper))
      refine ⟨b,?_,?_⟩
      · rw [roundedGridRows_succ,explicitCuts]
        exact List.mem_cons_of_mem _ hb
      · rwa [actualGridCutValues_succ_succ,actualGridAggregate,← RealMoments.merge_assoc]

def roundedGridCuts {m : ℕ} (N k : ℕ) (data : Fin m → CellEndpoint) : List MomentAccumulator :=
  roundedCutMoments (roundedGridRows N k 0 data)

theorem roundedGridCuts_encloses {n k m c : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hB : cellMassNumerator m < cellMassDenominator (n+1)) (hc : c ≤ m)
    (data : Fin m → CellEndpoint) :
    ∃ b ∈ roundedGridCuts (n+1) k data, b.Encloses (actualGridAggregate (n+1) k 0
      (actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) c)) := by
  obtain ⟨b,hb,h⟩ := explicitCuts_encloses_actual (start:=0) hk hkn (by simpa only [Nat.zero_add] using hB)
    hc data MomentAccumulator.encloses_empty
  refine ⟨b,?_,?_⟩
  · unfold roundedGridCuts roundedCutMoments
    rwa [cutPrefixScan_eq]
  · rwa [RealMoments.empty_merge] at h

theorem pairRiskFormula_gridEnvelope {n k m c d : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hB : cellMassNumerator m < cellMassDenominator (n+1)) (hc : c ≤ m) (hd : d ≤ m)
    (data : Fin m → CellEndpoint) (base : ℤ) (hBase₀ : 0 ≤ base)
    (hBase : ∀ a ∈ roundedGridCuts (n+1) k data, base ≤ a.mean) :
    let ρ := (k:ℝ)/(n+2-k)
    let x := actualGridAggregate (n+1) k 0
      (actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) c)
    let y := actualGridAggregate (n+1) k 0
      (actualGridCutValues (fun j => (data j).lower) (fun j => (data j).upper) d)
    pairRiskFormula ρ (scaledMean k x) (scaledMean k y) (scaledSecond k x) (scaledSecond k y) ≤
      (gridEnvelopeNumerator (n+1) k base (roundedGridCuts (n+1) k data):ℝ)/
        (100*roundedEnvelopeDenominator (n+1) k) := by
  obtain ⟨a,ha,ha'⟩ := roundedGridCuts_encloses hk hkn hB hc data
  obtain ⟨b,hb,hb'⟩ := roundedGridCuts_encloses hk hkn hB hd data
  have hρ : 0 ≤ (k:ℝ)/(n+2-k) := by
    have hn' : (k:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hkn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith only [hn'])
  exact (roundedPair_upper ha' hb' hρ (hBase₀.trans (hBase a ha)) (hBase₀.trans (hBase b hb))).trans
    (by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      gridEnvelopeNumerator_sound hk hkn hBase ha hb)

end V8.RealModel.ScreenGrid