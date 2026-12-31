import V8Math.TreeDecoderDifference
import V8Math.TreeCapDiscrepancy
import V8Math.RankEntropy

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 530000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {n : ℕ}

def WeightedCountMoments (Q : Measure Ω) (P : Measure ℝ) (t ζ C : ℝ)
    (w x : Ω → Reports n) : Prop :=
  ∀ y ∈ Ici (treeBaseTail t),
    let c := tailIntensity P n y
    let X := fun ω => Ranks.weightedUpperCount (w ω) (x ω) y
    let Y := fun ω => Ranks.weightedUpperCount (fun _ => 1) (x ω) y
    Integrable X Q ∧ Integrable Y Q ∧
      (∫ ω, X ω ∂Q) = (∫ ω, Y ω ∂Q) ∧
      Integrable (fun ω => (X ω-Y ω)^2) Q ∧
      Integrable (fun ω => (X ω-c)^4) Q ∧ Integrable (fun ω => (Y ω-c)^4) Q ∧
      (∫ ω, (X ω-Y ω)^2 ∂Q) ≤ ζ*c ∧
      (∫ ω, (X ω-c)^4 ∂Q)+(∫ ω, (Y ω-c)^4 ∂Q) ≤ C*(c+c^2)

theorem weightedUpperCount_joint_meas {w x : Ω → Reports n} (mw : Measurable w) (mx : Measurable x) :
    Measurable (fun z : Ω × ℝ => Ranks.weightedUpperCount (w z.1) (x z.1) z.2) :=
  (Ranks.weightedUpperCount_meas n).comp (((mw.prodMk mx).comp measurable_fst).prodMk measurable_snd)

theorem weightedUpperCount_nonneg {w x : Reports n} (hw : ∀ i, 0 ≤ w i) (v : ℝ) :
    0 ≤ Ranks.weightedUpperCount w x v := by
  unfold Ranks.weightedUpperCount
  exact Finset.sum_nonneg fun i _ => by split <;> simp_all only [le_refl]

theorem weighted_tail_error {P : Measure ℝ} {μ ε t : ℝ}
    [IsProbabilityMeasure Q] {w x : Ω → Reports n} (mw : Measurable w) (mx : Measurable x)
    (hw : ∀ ω i, 0 ≤ w ω i)
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) {k : ℕ} (hk : 0 < k) {ζ C H β ρ : ℝ}
    (hζ : 0 < ζ) (hC : 0 < C) (hH : 0 < H) (hHK : 4*H^2 ≤ k)
    (hβ : 6*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) ≤ β)
    (hρ : 6*(2*√ζ*√(2*k)+√(32*C)/2) ≤ ρ*√k)
    (hLaw : WeightedCountMoments Q P t ζ C w x) :
    let E := fun ω => (Ranks.weightedTailIntegral k (treeBaseTail t) (w ω) (x ω)-
      Ranks.weightedTailIntegral k (treeBaseTail t) (fun _ => 1) (x ω))/(k:ℝ)
    MemLp E 2 Q ∧ |∫ ω, E ω ∂Q| ≤ β/((k:ℝ)*t) ∧
      √(∫ ω, E ω^2 ∂Q) ≤ ρ/(√(k:ℝ)*t) := by
  intro E
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht0 : 0 < t := by linarith
  have h := cap_tail_discrepancy hp hμ he hn ht hk1 hζ hC hH hHK
    (weightedUpperCount_joint_meas mw mx) (weightedUpperCount_joint_meas measurable_const mx)
    (fun z => weightedUpperCount_nonneg (hw z.1) z.2)
    (fun z => weightedUpperCount_nonneg (fun _ => zero_le_one) z.2) hLaw
  have hB := (div_le_div_of_nonneg_right hβ ht0.le)
  have hS := (div_le_div_of_nonneg_right hρ ht0.le)
  rw [show 6*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2)/t =
    (6/t)*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) by ring] at hB
  rw [show 6*(2*√ζ*√(2*k)+√(32*C)/2)/t =
    (6/t)*(2*√ζ*√(2*k)+√(32*C)/2) by ring] at hS
  have hOut := divide_correction_moments hk0 ht0 h.1 (h.2.1.trans hB) (h.2.2.trans hS)
  simpa only [E,Ranks.weightedTailIntegral_sub_eq] using hOut

theorem weighted_midpoint_error {P : Measure ℝ} {μ ε t : ℝ}
    [IsProbabilityMeasure Q] {w x : Ω → Reports n} (mw : Measurable w) (mx : Measurable x)
    (hw : ∀ ω i, 0 ≤ w ω i)
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) {k : ℕ} (hk : 0 < k) {ζ C H β ρ : ℝ}
    (hζ : 0 < ζ) (hC : 0 < C) (hH : 0 < H) (hHK : 4*H^2 ≤ k) (hρ0 : 0 ≤ ρ)
    (hβ : 6*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) ≤ β)
    (hρ : 6*(2*√ζ*√(2*k)+√(32*C)/2) ≤ ρ*√k)
    (hRight : WeightedCountMoments Q P t ζ C w x)
    (hLeft : WeightedCountMoments Q (P.map (fun v => -v)) t ζ C w (fun ω i => -x ω i)) :
    let D := fun ω => Ranks.weightedTailMidpoint k (treeBaseTail t) (w ω) (x ω)-
      Ranks.weightedTailMidpoint k (treeBaseTail t) (fun _ => 1) (x ω)
    MemLp D 2 Q ∧ |∫ ω, D ω ∂Q| ≤ β/((k:ℝ)*t) ∧
      √(∫ ω, D ω^2 ∂Q) ≤ ρ/(√(k:ℝ)*t) := by
  intro D
  have hRight' := weighted_tail_error mw mx hw hp hμ he hn ht hk hζ hC hH hHK hβ hρ hRight
  have hNeg : Measurable (fun ω i => -x ω i) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp mx).neg
  have hμ' : -μ ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hμ.2],by linarith [hμ.1]⟩
  have hLeft' := weighted_tail_error mw hNeg hw hp.reflect hμ' he hn ht hk hζ hC hH hHK hβ hρ hLeft
  have hh := half_difference_moments hRight'.1 hLeft'.1
    (div_nonneg hρ0 (by positivity : 0 ≤ √(k:ℝ)*t))
    hRight'.2.1 hLeft'.2.1 hRight'.2.2 hLeft'.2.2
  simpa only [D,Ranks.weightedTailMidpoint_sub_eq,Ranks.weightedTailIntegral_sub_eq] using hh

end Search
end
end V8.RealModel
