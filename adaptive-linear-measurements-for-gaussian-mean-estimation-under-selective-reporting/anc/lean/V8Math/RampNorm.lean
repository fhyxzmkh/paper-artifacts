import V8Math.RampSquare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {c M : ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

theorem ramp_energy (hc : 0 ≤ c) (mg : Measurable (Function.uncurry g))
    (hi : ∀ a ∈ Icc 0 c, MemLp (g a) 2 standardG ∧ gNorm (g a) ≤ M) :
    Integrable (fun x => ∫ a in Icc (0:ℝ) c, (c-a)*g a x^2) standardG ∧
    (∫ x, (∫ a in Icc (0:ℝ) c, (c-a)*g a x^2) ∂standardG) ≤ (c^2/2)*M^2 := by
  let F := fun p : ℝ × ℝ => (c-p.1)*g p.1 p.2^2
  let ρ := (volume : Measure ℝ).restrict (Icc 0 c)
  have mf : Measurable F := (measurable_const.sub measurable_fst).mul (mg.pow_const (2:ℕ))
  have hp : ∀ᵐ a ∂ρ, a ∈ Icc 0 c := ae_restrict_mem measurableSet_Icc
  have he (a) (ha : a ∈ Icc 0 c) :
      (∫ x, F (a,x) ∂standardG) ≤ (c-a)*M^2 := by
    dsimp only [F]
    rw [integral_const_mul,← gNorm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gNorm_nonneg _) (hi a ha).2 2)
      (sub_nonneg.mpr ha.2)
  have hu : Integrable (fun a => (c-a)*M^2) ρ :=
    ((continuous_const.sub continuous_id).mul continuous_const).integrableOn_Icc
  have hF : Integrable F (ρ.prod standardG) := by
    refine (integrable_prod_iff mf.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact hp.mono fun a ha => (hi a ha).1.integrable_sq.const_mul _
    · apply hu.mono' (mf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      filter_upwards [hp] with a ha
      have hnn (x) : 0 ≤ F (a,x) := mul_nonneg (sub_nonneg.mpr ha.2) (sq_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      simp_rw [Real.norm_of_nonneg (hnn _)]
      exact he a ha
  refine ⟨hF.integral_prod_right,?_⟩
  change (∫ x, ∫ a, F (a,x) ∂ρ ∂standardG) ≤ _
  rw [← integral_prod_symm _ hF,integral_prod _ hF]
  refine (integral_mono_ae hF.integral_prod_left hu (hp.mono he)).trans_eq ?_
  rw [integral_mul_const]
  exact congrArg (fun t => t*M^2) (ramp_mass hc)

theorem gNorm_ramp (hc : 0 < c) (hM : 0 ≤ M) (mg : Measurable (Function.uncurry g))
    (cg : ∀ x, Continuous (fun a => g a x))
    (hi : ∀ a ∈ Icc 0 c, MemLp (g a) 2 standardG ∧ gNorm (g a) ≤ M)
    (hf : MemLp f 2 standardG)
    (he : ∀ x, f x = ∫ a in Icc (0:ℝ) c, (c-a)*g a x) :
    gNorm f ≤ (c^2/2)*M := by
  obtain ⟨hj,hu⟩ := ramp_energy hc.le mg hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [gNorm_sq]
  have h := integral_mono hf.integrable_sq (hj.const_mul (c^2/2))
    (fun x => by rw [he];exact ramp_square hc (cg x))
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c^2/2)).trans_eq (by ring))

end
end V8.RealModel
