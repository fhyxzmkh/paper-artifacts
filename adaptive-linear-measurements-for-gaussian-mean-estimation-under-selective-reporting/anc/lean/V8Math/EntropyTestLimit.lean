import V8Math.EntropySequence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {X : Type} [MeasurableSpace X] {P : Measure X}

theorem normalized_test_limit {F : ℕ → X → ℝ} {f z : X → ℝ}
    (hf : Integrable f P) (h₀ : ∀ x, 0 ≤ f x) (ht : (∫ x, f x ∂P) = 1)
    (hi : ∀ n, Integrable (F n) P) (hp : ∀ n x, 0 ≤ F n x)
    (hn : ∀ n, (∫ x, F n x ∂P) = 1)
    (he : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (mz : Measurable z)
    (bz : UniformBound z) :
    Tendsto (fun n => ∫ x, F n x * z x ∂P) atTop (𝓝 (∫ x, f x * z x ∂P)) := by
  have hm : Tendsto (fun n => ∫ x, min (F n x) (f x) ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n => ((hi n).inf hf).aestronglyMeasurable) hf ?_ ?_
    · exact fun n => ae_of_all _ fun x =>
        (Real.norm_of_nonneg (le_min (hp n x) (h₀ x))).trans_le (min_le_right _ _)
    · filter_upwards [he] with x hx
      simpa only [min_self] using! hx.min (tendsto_const_nhds (x := f x))
  have hd : Tendsto (fun n => ∫ x, |F n x-f x| ∂P) atTop (𝓝 0) := by
    have h (n : ℕ) : (∫ x, |F n x-f x| ∂P) = 2-2*(∫ x, min (F n x) (f x) ∂P) := by
      have hu (x : X) : |F n x-f x| = F n x+f x-2*min (F n x) (f x) := by
        rcases le_total (F n x) (f x) with h|h
        · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
        · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
      have ha : Integrable (fun x => F n x+f x) P := (hi n).add hf
      have hb : Integrable (fun x => min (F n x) (f x)) P := (hi n).inf hf
      simp_rw [hu]
      rw [integral_sub ha (hb.const_mul _),integral_add (hi n) hf,integral_const_mul,hn,ht]
      ring
    simp_rw [h]
    rw [ht] at hm
    simpa using! (hm.const_mul (2:ℝ)).const_sub (2:ℝ)
  obtain ⟨M,hM,hb⟩ := bz
  have hz : UniformBound z := ⟨M,hM,hb⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => M*(∫ x, |F n x-f x| ∂P)) atTop (𝓝 0)
      by simpa using! hd.const_mul M)
  have ha : Integrable (fun x => F n x*z x-f x*z x) P :=
    (hz.mul_integrable mz (hi n)).sub (hz.mul_integrable mz hf)
  have hc : Integrable (fun x => M * |F n x - f x|) P := ((hi n).sub hf).abs.const_mul M
  rw [← integral_sub (hz.mul_integrable mz (hi n)) (hz.mul_integrable mz hf),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ha.norm hc ?_)
  intro x
  dsimp only
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

end
end V8.RealModel
