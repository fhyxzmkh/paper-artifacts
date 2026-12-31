import V8Math.ScreenCoinSplice
import V8Math.ScreenCoinStops
import V8Math.ScreenQuota

open MeasureTheory Set Function
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 190000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

private def seedReports (s : c.screenSeed.space) : Reports (c.pairs+c.pairs) := s

private def reportsSeed (s : Reports (c.pairs+c.pairs)) : c.screenSeed.space := s

private theorem seedReports_law :
    MeasurePreserving c.seedReports c.screenSeed.law (uniformSample (c.pairs+c.pairs)) :=
  MeasurePreserving.id (uniformSample (c.pairs+c.pairs))

private def chronologicalStop (α : ℝ) (y : BatchReplay.Answers m)
    (s : Reports (c.pairs+c.pairs)) : Fin (c.pairs+1) :=
  c.sideCoinDraws α true (c.reportsSeed s) y (.begin 0)

private theorem chronologicalStop_meas (α : ℝ) (y : BatchReplay.Answers m) :
    Measurable (c.chronologicalStop α y) := by
  have h : Measurable (fun s : c.screenSeed.space => (s,y)) :=
    measurable_id.prodMk (measurable_const (a := y))
  have hm := (c.upperCoinDraws_meas α).comp h
  exact hm

private theorem chronologicalStop_prefix (α : ℝ) (y : BatchReplay.Answers m)
    (s z : Reports (c.pairs+c.pairs))
    (h : ∀ j : Fin (c.pairs+c.pairs), j.val < (c.chronologicalStop α y s).val → s j = z j) :
    c.chronologicalStop α y s = c.chronologicalStop α y z :=
  c.upperCoinDraws_prefix α y (c.reportsSeed s) (c.reportsSeed z) h

/-- The active upper coins, the lower array including its unused suffix, and the unused upper coins. -/
def chronologicalCoins (α : ℝ) (y : BatchReplay.Answers m) (s : c.screenSeed.space) :
    Reports (c.pairs+c.pairs) :=
  ScreenCoinSplice.adaptiveSplice (n := c.pairs) (c.chronologicalStop α y) (c.seedReports s)

theorem chronologicalCoins_meas (α : ℝ) :
    Measurable (fun z : c.screenSeed.space × BatchReplay.Answers m =>
      c.chronologicalCoins α z.2 z.1) := by
  have he : (fun z : c.screenSeed.space × BatchReplay.Answers m =>
      c.chronologicalStop α z.2 (c.seedReports z.1)) =
      (fun z : c.screenSeed.space × BatchReplay.Answers m =>
        c.sideCoinDraws α true z.1 z.2 (.begin 0)) := rfl
  have hstop : Measurable (fun z : c.screenSeed.space × BatchReplay.Answers m =>
      c.chronologicalStop α z.2 (c.seedReports z.1)) := he.symm ▸ c.upperCoinDraws_meas α
  exact ScreenCoinSplice.adaptiveSplice_meas (n := c.pairs) hstop
    (c.seedReports_law.measurable.comp measurable_fst)

theorem chronologicalCoins_law (α : ℝ) (y : BatchReplay.Answers m) :
    MeasurePreserving (c.chronologicalCoins α y) c.screenSeed.law
      (uniformSample (c.pairs+c.pairs)) :=
  (ScreenCoinSplice.adaptiveSplice_law (n := c.pairs) (c.chronologicalStop α y)
    (c.chronologicalStop_meas α y) (c.chronologicalStop_prefix α y)).comp c.seedReports_law

/-- Independence of the chronological uniform array from the fixed report data. -/
theorem chronologicalCoins_joint_law {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (α : ℝ) {f : X → BatchReplay.Answers m} (hf : Measurable f) :
    MeasurePreserving (fun w : X × c.screenSeed.space => (w.1,c.chronologicalCoins α (f w.1) w.2))
      (ν.prod c.screenSeed.law) (ν.prod (uniformSample (c.pairs+c.pairs))) := by
  let g : X × c.screenSeed.space → c.screenSeed.space × BatchReplay.Answers m := fun w => (w.2,f w.1)
  have hg : Measurable g := measurable_snd.prodMk (hf.comp measurable_fst)
  have hcoin := (c.chronologicalCoins_meas α).comp hg
  have hprod := measurable_fst.prodMk hcoin
  have hm : Measurable (fun w : X × c.screenSeed.space => (w.1,c.chronologicalCoins α (f w.1) w.2)) := hprod
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  change c.screenSeed.law ((c.chronologicalCoins α (f x)) ⁻¹' (Prod.mk x ⁻¹' A)) =
    uniformSample (c.pairs+c.pairs) (Prod.mk x ⁻¹' A)
  have hFiber : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
  have h := (c.chronologicalCoins_law α (f x)).measure_preimage hFiber.nullMeasurableSet
  exact h

theorem chronologicalCoins_upper (α : ℝ) (y : BatchReplay.Answers m)
    (s : c.screenSeed.space) (i : Fin c.pairs)
    (hi : i.val < (c.sideCoinDraws α true s y (.begin 0)).val) :
    c.chronologicalCoins α y s (Fin.castAdd c.pairs i) = c.scanCoin true i.val s := by
  calc
    _ = c.seedReports s (Fin.castAdd c.pairs i) :=
      ScreenCoinSplice.fixedSplice_upper (c.chronologicalStop α y (c.seedReports s))
        (c.seedReports s) i hi
    _ = _ := by simp [scanCoin,seedReports,i.isLt]

theorem chronologicalCoins_lower (α : ℝ) (y : BatchReplay.Answers m)
    (s : c.screenSeed.space) (i : Fin c.pairs) :
    c.chronologicalCoins α y s ⟨(c.sideCoinDraws α true s y (.begin 0)).val+i.val,
      by have := i.isLt; have := (c.sideCoinDraws α true s y (.begin 0)).isLt; omega⟩ =
      c.scanCoin false i.val s := by
  calc
    _ = c.seedReports s (Fin.natAdd c.pairs i) :=
      ScreenCoinSplice.fixedSplice_lower (c.chronologicalStop α y (c.seedReports s))
        (c.seedReports s) i
    _ = _ := by simp [scanCoin,seedReports,i.isLt]

/-- The first L chronological coins have exactly the usual uniform-count law. -/
theorem chronologicalCoins_count (α : ℝ) (y : BatchReplay.Answers m)
    {L : ℕ} (hL : L ≤ c.pairs+c.pairs) (B : Set ℕ) :
    c.screenSeed.law.real {s | Ranks.below
      (fun j : Fin L => c.chronologicalCoins α y s (Fin.castLEEmb hL j)) α ∈ B} =
      Ranks.chance L B α := by
  have h := (TreeSearchParameters.restrict_coordinate_law
    (fun _ : Fin (c.pairs+c.pairs) => uniformCoin) (Fin.castLEEmb hL)).comp
      (c.chronologicalCoins_law α y)
  have hp := h.measureReal_preimage (Ranks.event_meas L B α).nullMeasurableSet
  exact hp

private theorem chance_short_eq_sum {n k : ℕ} {a : ℝ} (ha : a ∈ Icc 0 1) :
    Ranks.chance n (Iio k) a = ∑ j ∈ Finset.range k, Ranks.binWeight n j a := by
  have hU : Ranks.event n (Iio k) a = ⋃ j ∈ Finset.range k, Ranks.event n {j} a := by
    ext y
    simp only [Ranks.event, mem_ofPred_eq, mem_Iio, mem_iUnion, Finset.mem_range, mem_singleton_iff]
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨j,hj,e⟩ => e.symm ▸ hj⟩
  have hD : PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun j => Ranks.event n {j} a) := by
    intro i _ j _ h
    apply Set.disjoint_left.2
    intro y hi hj
    change Ranks.below y a = i at hi
    change Ranks.below y a = j at hj
    exact h (hi.symm.trans hj)
  unfold Ranks.chance
  rw [hU,measureReal_biUnion_finset hD (fun j _ => Ranks.event_meas n {j} a)]
  exact Finset.sum_congr rfl (fun j _ => Ranks.chance_eq ha n j)

theorem chronologicalCoins_shortBlock (y : BatchReplay.Answers m)
    (hk : c.retained ≤ 28) (hL : 2*c.retained+28 ≤ c.pairs+c.pairs) :
    c.screenSeed.law.real {s | Ranks.below (fun j : Fin (2*c.retained+28) =>
      c.chronologicalCoins (23/25) y s (Fin.castLEEmb hL j)) (23/25) < 2*c.retained} <
      (1:ℝ)/10^10 := by
  change c.screenSeed.law.real {s | Ranks.below (fun j : Fin (2*c.retained+28) =>
    c.chronologicalCoins (23/25) y s (Fin.castLEEmb hL j)) (23/25) ∈ Iio (2*c.retained)} < _
  rw [c.chronologicalCoins_count (23/25) y hL, chance_short_eq_sum (by norm_num : (23/25:ℝ) ∈ Icc 0 1)]
  exact ScreenGrid.shortBlock_probability hk

end
end V8.RealModel.ScreenReadPlan
