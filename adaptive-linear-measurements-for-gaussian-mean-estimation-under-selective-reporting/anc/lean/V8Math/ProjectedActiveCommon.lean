import V8Math.ProjectedOffLayer
import V8Math.ProjectedSubset

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace V8.RealModel
noncomputable section

private theorem projected_bounded_product_expectation {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f r : Ω → ℝ} {b : ℝ}
    (hf : MemLp f 2 μ) (mr : Measurable r) (hb : 0 ≤ b)
    (hr : ∀ x, |r x| ≤ b) :
    |∫ x, f x*r x ∂μ| ≤ b*√(∫ x, f x^2 ∂μ) := by
  have hR : MemLp r 2 μ :=
    MemLp.of_bound mr.aestronglyMeasurable b (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hr x)
  have hRS : (∫ x, r x^2 ∂μ) ≤ b^2 := by
    have hconst : Integrable (fun _ : Ω => b^2) μ := integrable_const _
    have hmono := integral_mono hR.integrable_sq hconst fun x => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (r x)) (hr x) 2
    simpa only [integral_const,probReal_univ,one_smul] using hmono
  have h := integral_cauchy hf hR
  change |∫ x, f x*r x ∂μ| ≤ √(∫ x, f x^2 ∂μ)*√(∫ x, r x^2 ∂μ) at h
  have hS : √(∫ x, r x^2 ∂μ) ≤ b := (sqrt_le_sqrt hRS).trans_eq (sqrt_sq hb)
  exact h.trans ((mul_le_mul_of_nonneg_left hS (sqrt_nonneg _)).trans_eq (mul_comm _ _))

/-- Integrating the common response on each active column set costs at most b₀ sqrt(mV). -/
theorem projected_active_common_bound {I J : Type} [Fintype I] [Fintype J]
    {P : Measure ℝ} [IsProbabilityMeasure P] {B : J → I → ℝ} (ho : OrthoRows B)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) {s ρ v : ℝ → ℝ}
    (hs : CenterTerm P s) (hρ : CenterTerm P ρ) (hv : CenterTerm P v)
    (hA₂ : Integrable (fun u => |ρ u| * s u^2) P) {z : (I → ℝ) → ℝ} (mz : Measurable z) :
    let A (i : I) := projectedResponseLayer P θ ψ ρ s (leverage B i) (projectedOffVelocity B v i) z
    let b₀ := (64/27)*|∫ x, ρ x*s x ∂P|+10*(∫ x, |ρ x| * s x^2 ∂P)
    |∑ i, ∫ t in (0:ℝ)..1, ∫ x, A i t x ∂repetitions I P| ≤
      b₀*√((Fintype.card J:ℝ)*(∫ x, v x^2 ∂P)) := by
  dsimp only
  classical
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let μ := repetitions I P
  let p := leverage B
  let U := projectedOffVelocity B v
  let r := projectedResponse θ ψ P ρ s
  let A (i : I) := projectedResponseLayer P θ ψ ρ s (p i) (U i) z
  let S (t : ℝ) := projectedThresholdSet p t
  let N (t : ℝ) := ((S t).card:ℝ)
  let b₀ := (64/27)*|∫ x, ρ x*s x ∂P|+10*(∫ x, |ρ x| * s x^2 ∂P)
  let V := ∫ x, v x^2 ∂P
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ b₀ :=
    add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hρs : Integrable (fun x => ρ x*s x) P := hρ.lp.integrable_mul hs.lp
  have mU (i : I) : Measurable (U i) :=
    Finset.measurable_sum _ fun j _ => (hv.meas.comp (measurable_pi_apply j)).const_mul _
  have hU (i : I) : MemLp (U i) 2 μ := projected_off_velocity_lp hv i
  have hA (i : I) : Integrable (Function.uncurry (A i)) (ν.prod μ) :=
    projected_response_layer_integrable hθ hψ hs hρ (p i) (mU i) ((hU i).integrable (by norm_num)) mz
  have hZA (t : ℝ) (x : I → ℝ) :
      (∑ i, A i t x) = (∑ i ∈ S t, U i x)*r t (z x) := by
    unfold A r projectedResponseLayer S projectedThresholdSet
    simp only [Finset.sum_filter,Finset.sum_mul,indicator_apply,mem_Iic,ite_mul,zero_mul]
  let L (t : ℝ) (x : I → ℝ) := ∑ i ∈ S t, U i x
  have hLim (t : ℝ) : MemLp (L t) 2 μ := memLp_finsetSum _ fun i _ => hU i
  have mr : Measurable (Function.uncurry r) :=
    (projected_response_continuous hθ hψ hρ.meas hs.meas hρs).measurable
  have hRm (t : ℝ) : Measurable (fun x => r t (z x)) := by
    have hm : Measurable (fun x : I → ℝ => (t,z x)) := measurable_const.prodMk mz
    change Measurable ((Function.uncurry r) ∘ (fun x : I → ℝ => (t,z x)))
    exact mr.comp hm
  have hpoint (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      |∫ x, L t x*r t (z x) ∂μ| ≤ b₀*√(N t)*√V := by
    have ht₁ : |t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩
    have hmag (x : I → ℝ) : |r t (z x)| ≤ b₀ :=
      (projected_response_bounds hθ hψ ht₁ hρ.meas hs.meas hρs hA₂ _ 0).1
    have hS : (∫ x, L t x^2 ∂μ) ≤ N t*V := projected_off_subset_second ho hv (S t)
    calc
      _ ≤ b₀*√(∫ x, L t x^2 ∂μ) := projected_bounded_product_expectation (hLim t) (hRm t) hb hmag
      _ ≤ b₀*√(N t*V) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hS) hb
      _ = _ := by
        have hN₀ : 0 ≤ N t := Nat.cast_nonneg _
        rw [sqrt_mul hN₀,mul_assoc]
  let G (u : ℝ × (I → ℝ)) := ∑ i, A i u.1 u.2
  let M (t : ℝ) := ∫ x, G (t,x) ∂μ
  have hG : Integrable G (ν.prod μ) := integrable_finsetSum _ fun i _ => hA i
  have hM : Integrable M ν := hG.integral_prod_left
  have hSum : (∑ i, ∫ t, (∫ x, A i t x ∂μ) ∂ν) = ∫ t, M t ∂ν := calc
    _ = ∑ i, ∫ u, Function.uncurry (A i) u ∂ν.prod μ := by
      exact Finset.sum_congr rfl fun i _ => (integral_prod _ (hA i)).symm
    _ = ∫ u, G u ∂ν.prod μ := (integral_finsetSum _ fun i _ => hA i).symm
    _ = _ := integral_prod G hG
  have hMform (t : ℝ) : M t = ∫ x, L t x*r t (z x) ∂μ := by
    change (∫ x, ∑ i, A i t x ∂μ) = _
    simp only [hZA,L]
  have hN : Integrable (fun t => √(N t)) ν := by
    have hm : Measurable (fun t => √(N t)) :=
      Real.continuous_sqrt.measurable.comp (projected_threshold_count_measurable p)
    refine Integrable.of_bound hm.aestronglyMeasurable (√(Fintype.card I:ℝ)) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    apply sqrt_le_sqrt
    change ((S t).card:ℝ) ≤ (Fintype.card I:ℝ)
    exact_mod_cast Finset.card_le_univ (S t)
  have hBound : Integrable (fun t => b₀*√(N t)*√V) ν :=
    (hN.const_mul b₀).mul_const (√V)
  have hAE : ∀ᵐ t ∂ν, |M t| ≤ b₀*√(N t)*√V := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    rw [hMform t]
    exact hpoint t ht
  have hMass : (∫ t, √(N t) ∂ν) ≤ √(Fintype.card J:ℝ) := by
    have h := projected_threshold_sqrt_mass (leverage_range ho)
    rw [leverage_trace ho,intervalIntegral.integral_of_le zero_le_one] at h
    exact h
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  change |∑ i, ∫ t, (∫ x, A i t x ∂μ) ∂ν| ≤ b₀*√((Fintype.card J:ℝ)*V)
  rw [hSum]
  calc
    _ ≤ ∫ t, |M t| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm M
    _ ≤ ∫ t, b₀*√(N t)*√V ∂ν := integral_mono_ae hM.abs hBound hAE
    _ ≤ _ := by
      rw [integral_mul_const,integral_const_mul,sqrt_mul (Nat.cast_nonneg _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hb) (sqrt_nonneg V)

end
end V8.RealModel
