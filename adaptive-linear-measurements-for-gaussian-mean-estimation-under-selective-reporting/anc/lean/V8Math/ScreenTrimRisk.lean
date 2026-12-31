import V8Math.ScreenTruncatedQuantile
import V8Math.ScreenTailFailures
import V8Math.OppositeExactRisk
import V8Math.ScreenPairRankRisk

open MeasureTheory Set Real ProbabilityTheory
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem loss_with_exception {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {L L' : X → ℝ} (hL : Integrable L P) (hL' : Integrable L' P)
    (hL'₀ : ∀ x, 0 ≤ L' x) {E : Set X} (hE : MeasurableSet E) {C : ℝ}
    (hEq : ∀ x ∉ E, L x ≤ L' x) (hBound : ∀ x ∈ E, L x ≤ C) :
    (∫ x, L x ∂P) ≤ (∫ x, L' x ∂P) + C*P.real E := by
  let f := E.indicator (fun _ => C)
  have hf : Integrable f P := (integrable_const C).indicator hE
  have hPoint (x : X) : L x ≤ L' x + f x := by
    by_cases hx : x ∈ E
    · rw [show f x = C from indicator_of_mem hx _]
      exact (hBound x hx).trans (le_add_of_nonneg_left (hL'₀ x))
    · rw [show f x = 0 from indicator_of_notMem hx _,add_zero]
      exact hEq x hx
  have h := integral_mono hL (hL'.add hf) hPoint
  change (∫ x, L x ∂P) ≤ ∫ x, L' x+f x ∂P at h
  rw [integral_add hL' hf] at h
  simp only [f,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm C] at h ⊢
  exact h

theorem opposite_trimmed_risk {n k : ℕ}
    (hn : 100 ≤ n) (hk : k ≤ 28) {μ ν : Measure ℝ} :
    let f := upperQuantile μ 8
    let g := upperQuantile ν 8
    let f' := truncatedQuantile μ 8 (100/(n:ℝ))
    let g' := truncatedQuantile ν 8 (100/(n:ℝ))
    (∫ u : Reports n, ((Ranks.average k f u-Ranks.average k g (Ranks.mirror u))/2)^2
      ∂uniformSample n) ≤
      (∫ u : Reports n, ((Ranks.average k f' u-Ranks.average k g' (Ranks.mirror u))/2)^2
        ∂uniformSample n)+32*exp (-36) := by
  let t := (100:ℝ)/n
  let f := upperQuantile μ 8
  let g := upperQuantile ν 8
  let f' := truncatedQuantile μ 8 t
  let g' := truncatedQuantile ν 8 t
  let P := uniformSample n
  let L := fun u : Reports n => ((Ranks.average k f u-Ranks.average k g (Ranks.mirror u))/2)^2
  let L' := fun u : Reports n => ((Ranks.average k f' u-Ranks.average k g' (Ranks.mirror u))/2)^2
  have hD {v w : ℝ} (hv : v ∈ Icc 0 8) (hw : w ∈ Icc 0 8) : ((v-w)/2)^2 ≤ 16 := by
    have h := abs_le.mpr ⟨show -(4:ℝ) ≤ (v-w)/2 by linarith only [hv.1,hw.2],
      show (v-w)/2 ≤ 4 by linarith only [hv.2,hw.1]⟩
    exact (sq_abs ((v-w)/2)).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num))
  have hL (u : Reports n) : L u ≤ 16 :=
    hD (rankAverage_mem (by norm_num) (upperQuantile_mem μ (by norm_num)) _)
      (rankAverage_mem (by norm_num) (upperQuantile_mem ν (by norm_num)) _)
  have hL' (u : Reports n) : L' u ≤ 16 :=
    hD (rankAverage_mem (by norm_num) (truncatedQuantile_range μ (by norm_num) t) _)
      (rankAverage_mem (by norm_num) (truncatedQuantile_range ν (by norm_num) t) _)
  have mL : Measurable L :=
    (((Ranks.average_meas n k (upperQuantile_antitone μ (B:=8) (by norm_num)).measurable).sub
      ((Ranks.average_meas n k (upperQuantile_antitone ν (B:=8) (by norm_num)).measurable).comp
        (Ranks.mirror_law n).measurable)).div_const 2).pow_const 2
  have mL' : Measurable L' :=
    (((Ranks.average_meas n k (truncatedQuantile_antitone μ (B:=8) (by norm_num) t).measurable).sub
      ((Ranks.average_meas n k (truncatedQuantile_antitone ν (B:=8) (by norm_num) t).measurable).comp
        (Ranks.mirror_law n).measurable)).div_const 2).pow_const 2
  have iL : Integrable L P := Integrable.of_mem_Icc 0 16 mL.aemeasurable
    (ae_of_all _ fun u => ⟨sq_nonneg _,hL u⟩)
  have iL' : Integrable L' P := Integrable.of_mem_Icc 0 16 mL'.aemeasurable
    (ae_of_all _ fun u => ⟨sq_nonneg _,hL' u⟩)
  let E := Ranks.event n (Iio k) t
  let D := Ranks.mirror ⁻¹' E
  have hE : MeasurableSet E := Ranks.event_meas _ _ _
  have hD' : MeasurableSet D := hE.preimage (Ranks.mirror_law n).measurable
  have hProb : P.real (E ∪ D) ≤ 2*exp (-36) := by
    have he : P.real D=P.real E := by
      rw [measureReal_def,← Measure.map_apply (Ranks.mirror_law n).measurable hE,
        (Ranks.mirror_law n).map_eq,← measureReal_def]
    have h := uniform_rank_shortage hn hk
    have hU := measureReal_union_le (μ:=P) E D
    change P.real E < exp (-36) at h
    linarith only [h,hU,he]
  have hGood (u : Reports n) (hu : u ∉ E ∪ D) : L u ≤ L' u := by
    have h₁ : k ≤ Ranks.below u t := le_of_not_gt fun h => hu (Or.inl h)
    have h₂ : k ≤ Ranks.below (Ranks.mirror u) t := le_of_not_gt fun h => hu (Or.inr h)
    unfold L L' f f' g g'
    rw [rankAverage_truncated_eq μ 8 t u h₁,rankAverage_truncated_eq ν 8 t (Ranks.mirror u) h₂]
  have h := loss_with_exception iL iL' (fun _ => sq_nonneg _) (hE.union hD') hGood (fun u _ => hL u)
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hProb (by norm_num : (0:ℝ) ≤ 16)])

theorem screen_four_and_trim_exception :
    (4:ℝ)*(1/10^10+2/10^8+2/10^9+2*exp (-36))+32*exp (-36) < 1/10^7 := by
  have hTwo : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hPow := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hTwo 36
  rw [← exp_natCast_mul,mul_one] at hPow
  have h := inv_anti₀ (by positivity : 0 < (2:ℝ)^36) hPow
  rw [← exp_neg] at h
  norm_num at h ⊢
  linarith only [h]

end ScreenGrid
end
end V8.RealModel