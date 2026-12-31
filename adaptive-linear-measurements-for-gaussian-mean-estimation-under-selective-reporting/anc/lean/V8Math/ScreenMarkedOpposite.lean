import V8Math.ScreenGridCoupling
import V8Math.ScreenMarkJoint

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def negatedPair (xy : ℝ × ℝ) : ℝ × ℝ := (-xy.1,-xy.2)

theorem negatedPair_meas : Measurable negatedPair := measurable_fst.neg.prodMk measurable_snd.neg

def markedRankInput (P : Measure ℝ) (r : ℕ) (α c B : ℝ) : Measure (ℝ × ℝ) :=
  (markedPairOutput P (r-1) α c B).map negatedPair

theorem markedRankInput_probability (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) (α c B : ℝ) :
    IsProbabilityMeasure (markedRankInput P r α c B) := by
  have : IsProbabilityMeasure (markedPairOutput P (r-1) α c B) :=
    (Measure.isProbabilityMeasure_map_iff (markedPair_meas P (r-1) α c B).aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff negatedPair_meas.aemeasurable).mpr inferInstance

theorem markedRank_first (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) (α c B : ℝ) :
    MeasurePreserving Prod.fst (markedRankInput P r α c B)
      ((markMarginal P (r-1) α c B).map fun x => -x) := by
  have h := markedPair_first P (r-1) α c B
  refine ⟨measurable_fst,?_⟩
  rw [markedRankInput,Measure.map_map measurable_fst negatedPair_meas,← h.map_eq,
    Measure.map_map (measurable_neg : Measurable (fun x : ℝ => -x)) measurable_fst]
  rfl

theorem markedRank_second (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) (α c B : ℝ) :
    MeasurePreserving Prod.snd (markedRankInput P r α c B)
      ((markMarginal (P.map fun x => -x) (r-1) α c B).map fun x => -x) := by
  have h := markedPair_second P (r-1) α c B
  refine ⟨measurable_snd,?_⟩
  rw [markedRankInput,Measure.map_map measurable_snd negatedPair_meas,← h.map_eq,
    Measure.map_map (measurable_neg : Measurable (fun x : ℝ => -x)) measurable_snd]
  rfl

def markedQuantile (P : Measure ℝ) (r : ℕ) (α c B : ℝ) : ℝ → ℝ :=
  upperQuantile (markMarginal P (r-1) α c B) B

theorem markedQuantile_antitone (P : Measure ℝ) (r : ℕ) (α c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Antitone (markedQuantile P r α c B) := upperQuantile_antitone _ hB

theorem markedQuantile_range (P : Measure ℝ) (r : ℕ) (α c : ℝ) {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    markedQuantile P r α c B x ∈ Icc 0 B := upperQuantile_mem _ hB _

theorem markedQuantile_law (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) (α c : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    uniformCoin.map (markedQuantile P r α c B) = markMarginal P (r-1) α c B := by
  have := markMarginal_probability P (r-1) α c B
  exact upperQuantile_law _ hB (markMarginal_support P (r-1) α c hB)

theorem markedRank_opposite (P : Measure ℝ) [IsProbabilityMeasure P] (n k r : ℕ)
    (α c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    let Q := markedRankInput P r α c B
    let f := markedQuantile P r α c B
    let g := markedQuantile (P.map (fun x => -x)) r α c B
    (∫ z, (Ranks.average k (Ranks.negClip B) (Ranks.firstOf z)-
      Ranks.average k (Ranks.negClip B) (Ranks.secondOf z))^2 ∂Measure.pi (fun _ : Fin n => Q)) ≤
      ∫ u : Reports n, (Ranks.average k f u-Ranks.average k g (Ranks.mirror u))^2 ∂uniformSample n := by
  let P' := P.map fun x => -x
  have : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff
    (measurable_id.neg : Measurable (fun x : ℝ => -x)).aemeasurable).mpr inferInstance
  let Q := markedRankInput P r α c B
  let f := markedQuantile P r α c B
  let g := markedQuantile P' r α c B
  have : IsProbabilityMeasure Q := markedRankInput_probability P r α c B
  have hf : Antitone f := markedQuantile_antitone P r α c hB
  have hg : Antitone g := markedQuantile_antitone P' r α c hB
  let a := fun u => -f u
  let b := fun u => -g u
  have ha : Monotone a := fun _ _ hu => neg_le_neg (hf hu)
  have hb : Monotone b := fun _ _ hu => neg_le_neg (hg hu)
  have haR (u : ℝ) : a u ∈ Icc (-B) 0 :=
    ⟨neg_le_neg (markedQuantile_range P r α c hB u).2,neg_nonpos.mpr (markedQuantile_range P r α c hB u).1⟩
  have hbR (u : ℝ) : b u ∈ Icc (-B) 0 :=
    ⟨neg_le_neg (markedQuantile_range P' r α c hB u).2,neg_nonpos.mpr (markedQuantile_range P' r α c hB u).1⟩
  have hX : MeasurePreserving Prod.fst Q (uniformCoin.map a) := by
    have h := markedRank_first P r α c B
    convert h using 1
    rw [← markedQuantile_law P r α c hB,Measure.map_map (measurable_neg : Measurable (fun x : ℝ => -x)) (show Measurable (markedQuantile P r α c B) from hf.measurable)]
    rfl
  have hY : MeasurePreserving Prod.snd Q (uniformCoin.map b) := by
    have h := markedRank_second P r α c B
    convert h using 1
    rw [← markedQuantile_law P' r α c hB,Measure.map_map (measurable_neg : Measurable (fun x : ℝ => -x)) (show Measurable (markedQuantile P' r α c B) from hg.measurable)]
    rfl
  simpa only [a,b,neg_neg] using Ranks.quantileCoupling_rank_loss (n:=n) (k:=k) hB ha hb haR hbR hX hY

end ScreenGrid
end
end V8.RealModel