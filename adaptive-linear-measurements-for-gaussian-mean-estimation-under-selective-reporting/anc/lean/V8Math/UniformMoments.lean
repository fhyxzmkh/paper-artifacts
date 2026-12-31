import V8Math.Coins
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- The product experiment in the tail-average argument. -/
def uniformSample (n : ℕ) : Measure (Reports n) :=
  Measure.pi (fun _ : Fin n => uniformCoin)

instance uniformSample_prob (n : ℕ) : IsProbabilityMeasure (uniformSample n) := by
  unfold uniformSample; infer_instance

theorem uniform_interval : uniformCoin = (volume : Measure ℝ).restrict (Ioc 0 1) :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

private theorem uniform_restrict {τ : ℝ} (ht : τ ≤ 1) :
    uniformCoin.restrict (Ioc 0 τ) = volume.restrict (Ioc 0 τ) := by
  rw [uniform_interval,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc le_rfl ht)]

/-- A deterministic threshold count and the positive logarithmic excess. -/
def cutHit (τ : ℝ) := (Ioc 0 τ).indicator (fun _ => (1:ℝ))
def logExcess (τ : ℝ) := (Ioc 0 τ).indicator (fun x => Real.log τ - Real.log x)

theorem cutHit_meas (τ : ℝ) : Measurable (cutHit τ) :=
  measurable_const.indicator measurableSet_Ioc

theorem cutHit_bounds (τ x : ℝ) : cutHit τ x ∈ Icc (0:ℝ) 1 := by
  unfold cutHit Set.indicator
  split <;> norm_num

theorem cutHit_mean {τ : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1) :
    (∫ x, cutHit τ x ∂uniformCoin) = τ := by
  unfold cutHit
  rw [integral_indicator measurableSet_Ioc,uniform_restrict ht,setIntegral_const,
    Measure.real_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hτ,smul_eq_mul,mul_one]

theorem logExcess_meas (τ : ℝ) : Measurable (logExcess τ) :=
  (measurable_const.sub Real.measurable_log).indicator measurableSet_Ioc

theorem logExcess_nn (τ x : ℝ) : 0 ≤ logExcess τ x := by
  by_cases hx : x ∈ Ioc 0 τ
  · rw [logExcess,indicator_of_mem hx]
    exact sub_nonneg.mpr (Real.log_le_log hx.1 hx.2)
  · rw [logExcess,indicator_of_notMem hx]

theorem logExcess_mean {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1) :
    (∫ x, logExcess τ x ∂uniformCoin) = τ := by
  unfold logExcess
  rw [integral_indicator measurableSet_Ioc,uniform_restrict ht,
    ← intervalIntegral.integral_of_le hτ.le,intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_log',intervalIntegral.integral_const,
    integral_log_from_zero,smul_eq_mul]
  ring

private theorem log_sq_calc {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun x => (Real.log τ - Real.log x)^2) (Ioc 0 τ) ∧
    (∫ x in Ioc 0 τ, (Real.log τ - Real.log x)^2) = 2*τ := by
  let F (x : ℝ) := x*((Real.log τ - Real.log x + 1)^2+1)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((Real.log τ - Real.log x)^2) x := by
    have hl := ((Real.hasDerivAt_log hx.ne').const_sub (Real.log τ)).add_const 1
    unfold F
    convert (hasDerivAt_id' x).mul ((hl.pow 2).add_const 1) using 1
    norm_num
    field_simp
    ring
  have hcont : ContinuousOn F (Icc 0 τ) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x
      have h₁ : Tendsto (fun y => Real.log y * Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.sqrt_eq_rpow] using
          tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)
      have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
        (show Tendsto Real.sqrt (𝓝 0) (𝓝 0) by
          simpa using (Real.continuous_sqrt.continuousAt (x:=0)).tendsto).mono_left
          nhdsWithin_le_nhds
      have hl := ((((hs.const_mul (Real.log τ)).sub h₁).add hs).pow 2).add
        (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) Filter.tendsto_id)
      have hf : ContinuousWithinAt F (Ioi 0) 0 := by
        change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
        rw [show F 0 = 0 by simp [F]]
        simp only [mul_zero,sub_self,add_zero,zero_pow (by decide : 2 ≠ 0)] at hl
        apply hl.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        change (Real.log τ * Real.sqrt y - Real.log y * Real.sqrt y + Real.sqrt y)^2 + y = F y
        rw [← sub_mul,← add_one_mul, mul_pow,Real.sq_sqrt (le_of_lt hy)]
        unfold F; ring
      exact hf.insert.mono (fun _ hy => hy.1.eq_or_lt.imp Eq.symm id)
    · exact (hd x h).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg
    (g':=fun x => (Real.log τ - Real.log x)^2) hcont (fun x hx => hd x hx.1)
    (fun _ _ => sq_nonneg _)
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hτ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hcont
        (fun x hx => hd x hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mpr hi)]
  unfold F; ring

theorem logExcess_sq {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1) :
    Integrable (fun x => (logExcess τ x)^2) uniformCoin ∧
    (∫ x, (logExcess τ x)^2 ∂uniformCoin) = 2*τ := by
  have he : (fun x => (logExcess τ x)^2) =
      (Ioc 0 τ).indicator (fun x => (Real.log τ - Real.log x)^2) := by
    funext x; unfold logExcess Set.indicator; split <;> simp
  rw [he,integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    IntegrableOn,uniform_restrict ht]
  exact log_sq_calc hτ

/-- A sum over the independent uniforms, with all coordinates observed. -/
def sampleSum {n : ℕ} (f : ℝ → ℝ) (y : Reports n) := ∑ i, f (y i)

theorem sample_mean {n : ℕ} {f : ℝ → ℝ} (hf : Integrable f uniformCoin) :
    Integrable (sampleSum f) (uniformSample n) ∧
    (∫ y, sampleSum f y ∂uniformSample n) = n * ∫ x, f x ∂uniformCoin := by
  have hp (i : Fin n) : MeasurePreserving (Function.eval i) (uniformSample n) uniformCoin :=
    measurePreserving_eval (fun _ => uniformCoin) i
  have hi (i : Fin n) : Integrable (fun y : Reports n => f (y i)) (uniformSample n) :=
    ((hp i).integrable_comp hf.aestronglyMeasurable).mpr hf
  have he (i : Fin n) :
      (∫ y, f (y i) ∂uniformSample n) = ∫ x, f x ∂uniformCoin := by
    have h := hp i
    have hm : AEStronglyMeasurable f ((uniformSample n).map (Function.eval i)) := by
      rw [h.map_eq]; exact hf.aestronglyMeasurable
    exact (integral_map h.measurable.aemeasurable hm).symm.trans (by rw [h.map_eq])
  unfold sampleSum
  constructor
  · exact integrable_finsetSum _ (fun i _ => hi i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

theorem uniform_excess_moments {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1) :
    (∫ y, sampleSum (logExcess τ) y ∂uniformSample n) = n*τ ∧
    (∫ y, sampleSum (fun x => (logExcess τ x)^2) y ∂uniformSample n) = 2*(n*τ) := by
  obtain ⟨isq,esq⟩ := logExcess_sq hτ ht
  have hm := (memLp_two_iff_integrable_sq (logExcess_meas τ).aestronglyMeasurable).mpr isq
  rw [(sample_mean (hm.integrable (by norm_num))).2,(sample_mean isq).2,esq,logExcess_mean hτ ht]
  exact ⟨rfl,by ring⟩

theorem cut_count_fluctuation {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 1) :
    (∫ y, (sampleSum (cutHit τ) y - n*τ)^2 ∂uniformSample n) ≤ n*τ := by
  have hm : MemLp (cutHit τ) 2 uniformCoin := MemLp.of_bound
    (cutHit_meas τ).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (cutHit_bounds τ x).1]; exact (cutHit_bounds τ x).2)
  have vh : Var[cutHit τ; uniformCoin] ≤ τ := by
    have h := variance_le_expectation_sq (μ:=uniformCoin) (cutHit_meas τ).aestronglyMeasurable
    have e : (cutHit τ)^2 = cutHit τ := by
      funext x; rw [Pi.pow_apply]; unfold cutHit Set.indicator; split <;> simp
    rwa [e,cutHit_mean hτ ht] at h
  obtain ⟨hi,he⟩ := sample_mean (n:=n) (hm.integrable (by norm_num))
  rw [cutHit_mean hτ ht] at he
  have hv := variance_eq_integral hi.aemeasurable
  rw [he] at hv
  rw [← hv]
  have h := variance_sum_pi (μ:=fun _ : Fin n => uniformCoin) (X:=fun _ => cutHit τ) (fun _ => hm)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have e : sampleSum (n:=n) (cutHit τ) = ∑ i : Fin n, fun y : Reports n => cutHit τ (y i) := by
    funext y; simp [sampleSum,Finset.sum_apply]
  rw [e,uniformSample,h]
  exact mul_le_mul_of_nonneg_left vh (by positivity)

end
end V8.RealModel
