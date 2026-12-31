import V8Math.SubsetCount
import V8Math.PilotSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m r : ℕ} {μ ε : ℝ} {P : Measure ℝ}

def grandAverage (x : Fin N → ℝ) := (∑ i, x i) / (N:ℝ)

theorem grandAverage_meas (N : ℕ) : Measurable (grandAverage (N := N)) := by
  unfold grandAverage
  fun_prop

theorem InBand.centered_moments (hp : InBand μ ε P) (he : ε ∈ Ioc (0:ℝ) 1) :
    MemLp (fun x => x-μ) 2 P ∧
    |∫ x, x-μ ∂P| ≤ capBiasUnit*ε ∧ (∫ x, (x-μ)^2 ∂P) ≤ 1+ε := by
  obtain ⟨h,hh,ht⟩ := hp.center_shape he.1 he.2
  have hu : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have h1 := hh.mean hu
  have h2 := hh.second hu
  rw [preserved_integral ht measurable_id'] at h1
  rw [preserved_integral ht (measurable_id'.pow_const 2)] at h2
  refine ⟨(hh.lp hu).comp_measurePreserving ht,?_,h2⟩
  have hz := mul_nonneg biasUnit_pos.le he.1.le
  rw [h1,abs_mul,abs_of_nonneg hz]
  exact mul_le_of_le_one_right hz hh.bias_bound

theorem average_bound (hp : InBand μ ε P) (he : ε ∈ Ioc (0:ℝ) 1) (hn : 1 ≤ N) :
    Integrable (fun x => (grandAverage x-μ)^2) (copies P N) ∧
    (∫ x, (grandAverage x-μ)^2 ∂copies P N) ≤
      (capBiasUnit*ε)^2 + (1+ε)/N := by
  let _ := hp.1
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  obtain ⟨hi,hm,hs⟩ := hp.centered_moments he
  have heq (x : Fin N → ℝ) : (grandAverage x-μ)^2 =
      (∑ i, (x i-μ))^2/(N:ℝ)^2 := by
    rw [grandAverage,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← div_pow,sub_div,mul_div_cancel_left₀ _ h0.ne']
  simp_rw [heq]
  refine ⟨(copies_sum_lp hi _).integrable_sq.div_const _,?_⟩
  have me : Measurable (fun x : ℝ => x-μ) := measurable_id'.sub_const _
  rw [integral_div,copies_second me hi,div_le_iff₀ (pow_pos h0 2)]
  have h1 := mul_le_mul_of_nonneg_left hs h0.le
  have h2 := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hm.trans (le_abs_self _)))
    (mul_nonneg h0.le (sub_nonneg.mpr hn'))
  have ht : (1+ε)/N*(N:ℝ)^2 = (N:ℝ)*(1+ε) := by field_simp
  linarith [mul_nonneg h0.le (sq_nonneg (capBiasUnit*ε))]

theorem average_subset (hn : 1 ≤ N) (hm : 1 ≤ m) (hr : 0 < r) (he : ε ∈ Ioc (0:ℝ) 1) :
    subsetMinimax N m r ε ≤ (capBiasUnit*ε)^2 + (1+ε)/N := by
  let j : Fin m := ⟨0,hm⟩
  let B (k : Fin m) (_ : Fin N) : ℝ := if k = j then 1 else 0
  let d (x : Fin m → ℝ) := x j/N
  have md : Measurable d := (measurable_pi_apply j).div_const _
  refine static_subset_le he.1.le hr B (fun i k => by unfold B;split <;> simp) md ?_
  intro μ hμ P hp
  let _ := hp.1
  have ht (x : Fin N → ℝ) : d (fun k => rowRead (B k) x) = grandAverage x := by
    simp [d,B,rowRead,grandAverage]
  simp_rw [ht]
  have ha := average_bound hp he hn
  exact (clip_loss_le (grandAverage_meas _) hμ ha.1).trans ha.2

end
end V8.RealModel
