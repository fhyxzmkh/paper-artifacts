import V8Math.TreeLogBiasIntegral
import V8Math.TreeProductEnvelope

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

theorem cap_tail_discrepancy {P : Measure ℝ} {μ ε t : ℝ} {n : ℕ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) {k ζ C H : ℝ}
    (hk : 1 ≤ k) (hζ : 0 < ζ) (hC : 0 < C) (hH : 0 < H) (hHK : 4*H^2 ≤ k)
    {X Y : Ω × ℝ → ℝ} (mX : Measurable X) (mY : Measurable Y)
    (hX0 : ∀ z, 0 ≤ X z) (hY0 : ∀ z, 0 ≤ Y z)
    (hLaw : ∀ y ∈ Ici (treeBaseTail t),
      let c := tailIntensity P n y
      Integrable (fun ω => X (ω,y)) Q ∧ Integrable (fun ω => Y (ω,y)) Q ∧
      (∫ ω, X (ω,y) ∂Q) = (∫ ω, Y (ω,y) ∂Q) ∧
      Integrable (fun ω => (X (ω,y)-Y (ω,y))^2) Q ∧
      Integrable (fun ω => (X (ω,y)-c)^4) Q ∧
      Integrable (fun ω => (Y (ω,y)-c)^4) Q ∧
      (∫ ω, (X (ω,y)-Y (ω,y))^2 ∂Q) ≤ ζ*c ∧
      (∫ ω, (X (ω,y)-c)^4 ∂Q)+(∫ ω, (Y (ω,y)-c)^4 ∂Q) ≤ C*(c+c^2)) :
    let D := fun ω => ∫ y in Ici (treeBaseTail t), min (X (ω,y)) k-min (Y (ω,y)) k
    MemLp D 2 Q ∧
      |∫ ω, D ω ∂Q| ≤ (6/t)*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) ∧
      √(∫ ω, (D ω)^2 ∂Q) ≤ (6/t)*(2*√ζ*√(2*k)+√(32*C)/2) := by
  intro D
  let S := Ici (treeBaseTail t)
  let ν := volume.restrict S
  let c := tailIntensity P n
  let F := fun z : Ω × ℝ => min (X z) k-min (Y z) k
  let w := capStdLogEnvelope k ζ C ∘ fun y => log (c y)
  let b := capBiasLogEnvelope k ζ C H ∘ fun y => log (c y)
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have mF : Measurable F := (mX.min measurable_const).sub (mY.min measurable_const)
  have hlog : Measurable (fun y => log (c y)) :=
    tailIntensity_log_measurable (hp.full (by linarith [he.2])) n
  have mw : Measurable w := (capStdLogEnvelope_meas k ζ C).comp hlog
  have hw (y : ℝ) : 0 < w y := by
    change 0 < capStdLogEnvelope k ζ C (log (c y))
    unfold capStdLogEnvelope
    split <;> positivity
  have hStd := capStdLogEnvelope_integral (ζ:=ζ) (C:=C) hk0
  have hBias := capBiasLogEnvelope_integral (ζ:=ζ) (C:=C) hk0 hH
  have hW := tailIntensity_log_integral_bound hp hμ he hn ht (capStdLogEnvelope_meas k ζ C)
    (capStdLogEnvelope_nonneg hk0.le) hStd.1
  have hB := tailIntensity_log_integral_bound hp hμ he hn ht (capBiasLogEnvelope_meas k ζ C H)
    (capBiasLogEnvelope_nonneg hk0 hC.le) hBias.1
  have hWpos : 0 < ∫ y, w y ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (hw y).le) hW.1).mpr
    have hs : Function.support w = univ := by
      ext y
      simp [Function.mem_support,(hw y).ne']
    rw [hs,Measure.restrict_apply_univ,Real.volume_Ici]
    exact ENNReal.zero_lt_top
  have hLocal (y : ℝ) (hy : y ∈ S) :
      Integrable (fun ω => (F (ω,y))^2) Q ∧
      (∫ ω, (F (ω,y))^2 ∂Q) ≤ (w y)^2 ∧ |∫ ω, F (ω,y) ∂Q| ≤ b y := by
    obtain ⟨hX,hY,hm,hI,hX₄,hY₄,h₂,h₄⟩ := hLaw y hy
    have hp' : 0 < c y :=
      tailIntensity_pos (hp.full (by linarith [he.2])) hn y
    have hS := cap_difference_second_envelope hk hp' hζ.le hC.le
      hX.aemeasurable hY.aemeasurable (ae_of_all _ fun ω => hX0 (ω,y))
      (ae_of_all _ fun ω => hY0 (ω,y)) hI hX₄ hY₄ h₂ h₄
    refine ⟨(cap_difference_second k hX.aemeasurable hY.aemeasurable hI).1,hS,?_⟩
    change |∫ ω, min (X (ω,y)) k-min (Y (ω,y)) k ∂Q| ≤ b y
    have hMinX : Integrable (fun ω => min (X (ω,y)) k) Q := hX.inf (integrable_const _)
    have hMinY : Integrable (fun ω => min (Y (ω,y)) k) Q := hY.inf (integrable_const _)
    rw [integral_sub hMinX hMinY]
    refine le_trans ?_ (capBiasLogEnvelope_ge hk hζ.le hC.le hH hHK hp')
    split_ifs with hy'
    · exact cap_mean_difference_le k hX hY hI h₂
    · have hne : c y ≠ k := by
        intro h
        apply hy'
        rw [h,sub_self,abs_zero]
        positivity
      exact (cap_mean_difference_fourth hne hX hY hX₄ hY₄ hm).trans
        (div_le_div_of_nonneg_right h₄ (by positivity))
  have hA : ∀ᵐ y ∂ν, y ∈ S := ae_restrict_mem measurableSet_Ici
  have hI := hA.mono fun y hy => (hLocal y hy).1
  have hS := hA.mono fun y hy => (hLocal y hy).2.1
  have hBW := hA.mono fun y hy => (hLocal y hy).2.2
  have hprod := integrable_product_of_second_envelope mF mw (ae_of_all _ hw) hW.1 hI hS
  have hD := integrate_second_envelope_with_moment (ae_of_all _ hw) hW.1 hWpos
    hprod.1 hprod.2 hS
  have hM : MemLp D 2 Q :=
    (memLp_two_iff_integrable_sq hprod.1.integral_prod_left.aestronglyMeasurable).mpr hD.1
  have hMb := mean_integrated_envelope hprod.1 hB.1 hBW
  have hMs := sqrt_le_sqrt hD.2
  rw [sqrt_sq hWpos.le] at hMs
  have hSb : (∫ y, w y ∂ν) ≤ (6/t)*(2*√ζ*√(2*k)+√(32*C)/2) := hStd.2 ▸ hW.2
  have hBb : (∫ y, b y ∂ν) ≤ (6/t)*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) := hBias.2 ▸ hB.2
  exact ⟨hM,hMb.trans hBb,hMs.trans hSb⟩

end Search
end
end V8.RealModel
