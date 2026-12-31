import V8Math.ScreenTruncatedQuantile
import V8Math.ScreenTailFailures
import V8Math.ScreenMarkJoint

open MeasureTheory Set Real
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def aboveCount {n : ℕ} (y : Reports n) (q : ℝ) :=
  ∑ i, if q < y i then 1 else 0

theorem aboveCount_meas (n : ℕ) (q : ℝ) : Measurable (fun y : Reports n => aboveCount y q) := by
  unfold aboveCount
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const

theorem iid_upper_shortage {n k : ℕ} (hn : 100 ≤ n) (hk : k ≤ 28)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {B q : ℝ} (hB : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (hq0 : 0 ≤ q) (hqB : q < B) (hq : 100/(n:ℝ) ≤ μ.real (Ioi q)) :
    (copies μ n).real {y | aboveCount y q < k} < exp (-36) := by
  let f := upperQuantile μ B
  have hB₀ : 0 ≤ B := hq0.trans hqB.le
  have hMap : MeasurePreserving f uniformCoin μ :=
    ⟨(upperQuantile_antitone μ hB₀).measurable,upperQuantile_law μ hB₀ hB⟩
  have hLaw : MeasurePreserving (fun u : Reports n => fun i => f (u i)) (uniformSample n) (copies μ n) :=
    measurePreserving_pi (fun _ => uniformCoin) (fun _ => μ) (f := fun _ => f) (fun _ => hMap)
  have hm : MeasurableSet {y : Reports n | aboveCount y q < k} :=
    measurableSet_lt (aboveCount_meas n q) measurable_const
  rw [measureReal_def,← hLaw.map_eq,Measure.map_apply hLaw.measurable hm,← measureReal_def]
  have hSub : (fun u : Reports n => fun i => f (u i)) ⁻¹' {y : Reports n | aboveCount y q < k} ⊆
      Ranks.event n (Iio k) (100/(n:ℝ)) := by
    intro u hu
    change aboveCount (fun i => f (u i)) q < k at hu
    have he : aboveCount (fun i => f (u i)) q = Ranks.below u (survival μ q) := by
      simp only [aboveCount,Ranks.below,lt_upperQuantile_iff μ hq0 hqB,f]
    rw [he] at hu
    have hM : Ranks.below u (100/(n:ℝ)) ≤ Ranks.below u (survival μ q) := by
      unfold Ranks.below
      apply Finset.sum_le_sum
      intro i _
      by_cases h : u i < (100:ℝ)/n
      · rw [ite_eq_left h,ite_eq_left]
        rw [survival_eq_measureReal]
        exact h.trans_le hq
      · simp only [ite_eq_right h,Nat.zero_le]
    exact hM.trans_lt hu
  exact (measureReal_mono (μ:=uniformSample n) hSub).trans_lt (uniform_rank_shortage hn hk)

theorem paired_large_report_probability {P : Measure ℝ} {μ : ℝ}
    (hP : InBand μ (1/2) P) (n : ℕ) :
    (copies P (2*n)).real {y : Reports (2*n) | ∃ i, 8 < |y i-μ|} ≤ 6*(n:ℝ)*Q 8 := by
  have _ := hP.1
  let E := {x : ℝ | 8 < |x-μ|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).abs.measurable : Measurable (fun x : ℝ => |x-μ|))
  have hSplit : E = Iio (μ-8) ∪ Ioi (μ+8) := by
    ext x
    change 8 < |x-μ| ↔ x < μ-8 ∨ μ+8 < x
    rw [← not_le,abs_le,not_and_or]
    exact or_congr (by rw [not_le]; constructor <;> intro h <;> linarith only [h])
      (by rw [not_le]; constructor <;> intro h <;> linarith only [h])
  let P' := P.map fun x : ℝ => -x
  have hP' : InBand (-μ) (1/2) P' := hP.reflect
  have h₁ := (band_event (le_refl (1/2:ℝ)) hP' (measurableSet_Ioi (a:= -μ+8))).2
  rw [real_tail,show -μ+8-(-μ)=8 by ring] at h₁
  have hNeg : P'.real (Ioi (-μ+8)) = P.real (Iio (μ-8)) := by
    have he : (fun x : ℝ => -x) ⁻¹' Ioi (-μ+8) = Iio (μ-8) := by
      ext x
      change -μ+8 < -x ↔ x < μ-8
      constructor <;> intro h <;> linarith only [h]
    dsimp only [P']
    rw [measureReal_def,Measure.map_apply measurable_neg measurableSet_Ioi,he,measureReal_def]
  rw [hNeg] at h₁
  have h₂ := (band_event (le_refl (1/2:ℝ)) hP (measurableSet_Ioi (a:=μ+8))).2
  rw [real_tail,show μ+8-μ=8 by ring] at h₂
  have hBound : P.real E ≤ 3*Q 8 := by
    rw [hSplit]
    have h := measureReal_union_le (μ:=P) (Iio (μ-8)) (Ioi (μ+8))
    linarith only [h,h₁,h₂]
  have hMap (i : Fin (2*n)) : MeasurePreserving (fun y : Reports (2*n) => y i) (copies P (2*n)) P :=
    measurePreserving_eval (fun _ => P) i
  have hPi : {y : Reports (2*n) | ∃ i, 8 < |y i-μ|} =
      ⋃ i : Fin (2*n), (fun y : Reports (2*n) => y i) ⁻¹' E := by ext y; simp [E]
  rw [hPi]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have he (i : Fin (2*n)) :
      (copies P (2*n)).real ((fun y : Reports (2*n) => y i) ⁻¹' E)=P.real E := by
    rw [measureReal_def,← Measure.map_apply (hMap i).measurable hE,(hMap i).map_eq,← measureReal_def]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg (α:=ℝ) n)]

end ScreenGrid
end
end V8.RealModel