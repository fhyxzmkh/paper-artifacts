import V8Math.ProjectedOffLayer

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace V8.RealModel
noncomputable section

/-- The change from a column-specific response argument to the common response argument. -/
theorem projected_response_layer_replace {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {P : Measure ℝ} [IsProbabilityMeasure P]
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) {s ρ : ℝ → ℝ}
    (hs : CenterTerm P s) (hρ : CenterTerm P ρ)
    (hA₂ : Integrable (fun u => |ρ u| * s u^2) P)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) {U z r : Ω → ℝ}
    (mU : Measurable U) (mz : Measurable z) (mr : Measurable r)
    (hU : MemLp U 2 Q) (hr : MemLp r 2 Q) :
    let A := projectedResponseLayer P θ ψ ρ s q U (fun x => z x-q*r x)
    let B := projectedResponseLayer P θ ψ ρ s q U z
    let C := 10*|∫ x, ρ x*s x ∂P|+46*(∫ x, |ρ x| * s x^2 ∂P)
    |(∫ t in (0:ℝ)..1, ∫ x, A t x ∂Q)-(∫ t in (0:ℝ)..1, ∫ x, B t x ∂Q)| ≤
      C*q^2*(∫ x, |U x| * |r x| ∂Q) := by
  dsimp only
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let A : ℝ × Ω → ℝ := Function.uncurry
    (projectedResponseLayer P θ ψ ρ s q U (fun x => z x-q*r x))
  let B : ℝ × Ω → ℝ := Function.uncurry (projectedResponseLayer P θ ψ ρ s q U z)
  let C := 10*|∫ x, ρ x*s x ∂P|+46*(∫ x, |ρ x| * s x^2 ∂P)
  let d (x : Ω) := C*q*(|U x| * |r x|)
  let f := (Iic q).indicator (fun _ : ℝ => (1:ℝ))
  have hi := hU.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hA : Integrable A (ν.prod Q) :=
    projected_response_layer_integrable hθ hψ hs hρ q mU hi (mz.sub (mr.const_mul q))
  have hB : Integrable B (ν.prod Q) :=
    projected_response_layer_integrable hθ hψ hs hρ q mU hi mz
  have hρs : Integrable (fun x => ρ x*s x) P := hρ.lp.integrable_mul hs.lp
  have hUr : Integrable (fun x => |U x| * |r x|) Q := by
    change Integrable ((fun x : Ω => |U x|) * (fun x : Ω => |r x|)) Q
    simpa only [Real.norm_eq_abs] using hU.norm.integrable_mul hr.norm
  have hd : Integrable d Q := hUr.const_mul (C*q)
  have hf : Integrable f ν := (integrable_const _).indicator measurableSet_Iic
  have hm : Integrable (fun u : ℝ × Ω => f u.1*d u.2) (ν.prod Q) := hf.mul_prod hd
  have ht : ∀ᵐ u ∂ν.prod Q, u.1 ∈ Ioc (0:ℝ) 1 :=
    (measurePreserving_fst (ν := Q)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)
  have hAE : ∀ᵐ u ∂ν.prod Q, |A u-B u| ≤ f u.1*d u.2 := by
    filter_upwards [ht] with u hu
    let z₀ := z u.2-q*r u.2
    have huB : |u.1| ≤ 1 := by rw [abs_of_nonneg hu.1.le]; exact hu.2
    by_cases hq' : u.1 ∈ Iic q
    · have hR := (projected_response_bounds hθ hψ huB hρ.meas hs.meas hρs hA₂ z₀ (z u.2)).2
      have hdist : |z₀-z u.2| = q*|r u.2| := by
        rw [show z₀-z u.2 = -(q*r u.2) by unfold z₀; ring,
          abs_neg,abs_mul,abs_of_nonneg hq.1]
      rw [hdist] at hR
      simp only [A,B,f,Function.uncurry,projectedResponseLayer,indicator_of_mem hq',one_mul,
        ← mul_sub,abs_mul]
      exact (mul_le_mul_of_nonneg_left hR (abs_nonneg _)).trans (le_of_eq (by unfold d; ring))
    · simp only [A,B,f,Function.uncurry,projectedResponseLayer,indicator_of_notMem hq',
        sub_zero,abs_zero,zero_mul,le_refl]
  have hm₀ : (∫ t, f t ∂ν) = q := by
    unfold ν f
    rw [projected_integral_cutoff hq,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  change |(∫ t, ∫ x, A (t,x) ∂Q ∂ν)-(∫ t, ∫ x, B (t,x) ∂Q ∂ν)| ≤ _
  rw [← integral_prod A hA,← integral_prod B hB,← integral_sub hA hB]
  calc
    _ ≤ (∫ u, |A u-B u| ∂ν.prod Q) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν.prod Q) (fun u => A u-B u))
    _ ≤ ∫ u : ℝ × Ω, f u.1*d u.2 ∂ν.prod Q := integral_mono_ae (hA.sub hB).abs hm hAE
    _ = _ := by rw [integral_prod_mul f d,hm₀]; unfold d; rw [integral_const_mul]; ring

end
end V8.RealModel
