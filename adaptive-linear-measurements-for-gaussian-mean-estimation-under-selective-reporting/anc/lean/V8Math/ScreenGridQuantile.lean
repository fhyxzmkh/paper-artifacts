import V8Math.OrderEvent
import Mathlib.Probability.CDF

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def survival (μ : Measure ℝ) (x : ℝ) := 1-cdf μ x
def quantileSet (μ : Measure ℝ) (B : ℝ) (u : ℝ) :=
  {x | x ∈ Icc 0 B ∧ u < survival μ x} ∪ {0}
def upperQuantile (μ : Measure ℝ) (B : ℝ) (u : ℝ) := sSup (quantileSet μ B u)

private theorem quantileSet_nonempty (μ : Measure ℝ) (B u : ℝ) :
    (quantileSet μ B u).Nonempty := ⟨0,Or.inr rfl⟩

private theorem quantileSet_bdd (μ : Measure ℝ) {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    BddAbove (quantileSet μ B u) := ⟨B,fun z hz => by
  rcases hz with hz|hz
  · exact hz.1.2
  · simpa only [mem_singleton_iff.mp hz] using hB⟩

theorem upperQuantile_mem (μ : Measure ℝ) {B : ℝ} (hB : 0 ≤ B) (u : ℝ) :
    upperQuantile μ B u ∈ Icc 0 B := by
  refine ⟨le_csSup (quantileSet_bdd μ hB u) (Or.inr rfl),csSup_le (quantileSet_nonempty μ B u) ?_⟩
  intro x hx
  rcases hx with hx|hx
  · exact hx.1.2
  · simpa only [mem_singleton_iff.mp hx] using hB

theorem upperQuantile_antitone (μ : Measure ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Antitone (upperQuantile μ B) := by
  intro u v huv
  apply csSup_le_csSup (quantileSet_bdd μ hB u) (quantileSet_nonempty μ B v)
  rintro x (hx|hx)
  · exact Or.inl ⟨hx.1,huv.trans_lt hx.2⟩
  · exact Or.inr hx

theorem survival_antitone (μ : Measure ℝ) : Antitone (survival μ) :=
  fun _ _ h => sub_le_sub_left ((cdf μ).mono h) _

theorem survival_rightContinuous (μ : Measure ℝ) (x : ℝ) :
    ContinuousWithinAt (survival μ) (Ioi x) x :=
  continuousWithinAt_const.sub (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x))

theorem lt_upperQuantile_iff (μ : Measure ℝ) {B x u : ℝ} (hx : 0 ≤ x) (hxB : x < B) :
    x < upperQuantile μ B u ↔ u < survival μ x := by
  have hB : 0 ≤ B := hx.trans hxB.le
  constructor
  · intro h
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup (quantileSet_nonempty μ B u) h
    rcases hy with hy|hy
    · exact hy.2.trans_le (survival_antitone μ hxy.le)
    · rw [mem_singleton_iff.mp hy] at hxy
      exact (hxy.not_ge hx).elim
  · intro h
    have hLim := (survival_rightContinuous μ x).tendsto
    have h0 : ∀ᶠ y in 𝓝[>] x, u < survival μ y :=
      hLim.eventually (Ioi_mem_nhds h)
    have h1 : ∀ᶠ y in 𝓝[>] x, y < B :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxB)
    have h2 : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    obtain ⟨y,hu,hy,hxy⟩ := (h0.and (h1.and h2)).exists
    exact hxy.trans_le (le_csSup (quantileSet_bdd μ hB u)
      (Or.inl ⟨⟨hx.trans hxy.le,hy.le⟩,hu⟩))

theorem survival_eq_measureReal (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survival μ x = μ.real (Ioi x) := by
  rw [survival,cdf_eq_real,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]

theorem upperQuantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] {B : ℝ}
    (hB : 0 ≤ B) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
    Measure.map (upperQuantile μ B) uniformCoin = μ := by
  have hm : Measurable (upperQuantile μ B) := (upperQuantile_antitone μ hB).measurable
  let ν := Measure.map (upperQuantile μ B) uniformCoin
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf ν μ
  apply StieltjesFunction.ext
  intro x
  by_cases hx : x < 0
  · have hμ : μ (Iic x)=0 := by
      have h : ∀ᵐ z ∂μ, z ∉ Iic x := hs.mono (fun z hz h => hx.not_ge (hz.1.trans h))
      simpa only [ae_iff,not_not,ofPred_mem_eq] using h
    have hν : ν (Iic x)=0 := by
      rw [Measure.map_apply hm measurableSet_Iic]
      have he : (upperQuantile μ B) ⁻¹' Iic x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun u hu => hx.not_ge ((upperQuantile_mem μ hB u).1.trans hu))
      rw [he,measure_empty]
    rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,hμ,hν]
  by_cases hxb : x < B
  · have hPre : (upperQuantile μ B) ⁻¹' Ioi x = Iio (survival μ x) :=
      Set.ext fun u => lt_upperQuantile_iff μ (le_of_not_gt hx) hxb
    have hSurv : survival μ x ∈ Icc 0 1 := by
      rw [survival_eq_measureReal]
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    have h : ν.real (Ioi x) = μ.real (Ioi x) := by
      change (Measure.map (upperQuantile μ B) uniformCoin).real (Ioi x) = _
      rw [measureReal_def,Measure.map_apply hm measurableSet_Ioi,hPre,← measureReal_def,
        Ranks.coin_prob hSurv,survival_eq_measureReal]
    rw [← survival_eq_measureReal ν,← survival_eq_measureReal μ,survival,survival] at h
    linarith only [h]
  · have hμ : μ (Ioi x)=0 := by
      have h : ∀ᵐ z ∂μ, z ∉ Ioi x := hs.mono (fun z hz h => hxb (h.trans_le hz.2))
      simpa only [ae_iff,not_not,ofPred_mem_eq] using h
    have hν : ν (Ioi x)=0 := by
      rw [Measure.map_apply hm measurableSet_Ioi]
      have he : (upperQuantile μ B) ⁻¹' Ioi x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun u hu => hxb (hu.trans_le (upperQuantile_mem μ hB u).2))
      rw [he,measure_empty]
    have hzμ : survival μ x=0 := by rw [survival_eq_measureReal,measureReal_def,hμ,ENNReal.toReal_zero]
    have hzν : survival ν x=0 := by rw [survival_eq_measureReal,measureReal_def,hν,ENNReal.toReal_zero]
    unfold survival at hzμ hzν
    linarith only [hzμ,hzν]

end ScreenGrid
end
end V8.RealModel