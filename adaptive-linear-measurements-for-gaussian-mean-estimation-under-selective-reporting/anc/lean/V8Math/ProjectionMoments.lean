import V8Math.CapBayes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem half_residual_bound {L₁ L₂ a : Ω → ℝ}
    (h₁ : MemLp L₁ 2 P) (h₂ : MemLp L₂ 2 P) (ha : MemLp a 2 P) {C : ℝ}
    (hr₁ : (∫ z, (L₁ z - 1 - a z)^2 ∂P) ≤ C)
    (hr₂ : (∫ z, (L₂ z - 1 + a z)^2 ∂P) ≤ C) :
    (∫ z, (commonHalf L₁ L₂ z - 1)^2 ∂P) + (∫ z, (signedHalf L₁ L₂ z - a z)^2 ∂P) ≤ C := by
  obtain ⟨hw,hf⟩ := half_memLp h₁ h₂
  have i₁ : Integrable (fun z => (L₁ z - 1 - a z)^2) P :=
    ((h₁.sub (memLp_const 1)).sub ha).integrable_sq
  have i₂ : Integrable (fun z => (L₂ z - 1 + a z)^2) P :=
    ((h₂.sub (memLp_const 1)).add ha).integrable_sq
  have iw : Integrable (fun z => (commonHalf L₁ L₂ z - 1)^2) P :=
    (hw.sub (memLp_const 1)).integrable_sq
  have iF : Integrable (fun z => (signedHalf L₁ L₂ z - a z)^2) P :=
    (hf.sub ha).integrable_sq
  have e (z : Ω) : (commonHalf L₁ L₂ z - 1)^2 + (signedHalf L₁ L₂ z - a z)^2 =
      ((L₁ z-1-a z)^2 + (L₂ z-1+a z)^2)/2 := by
    unfold commonHalf signedHalf
    ring
  rw [← integral_add iw iF]
  simp_rw [e]
  rw [integral_div,integral_add i₁ i₂]
  linarith

theorem fiber_square_le {g : ℝ → ℝ} (hi : Integrable g standardG)
    (hs : Integrable (fun z => g z^2) standardG) :
    (∫ z, g z ∂standardG)^2 ≤ ∫ z, g z^2 ∂standardG := by
  let m := ∫ z, g z ∂standardG
  have h := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hs
    (fun z => by
      change 2*m*g z - m^2 ≤ g z^2
      nlinarith [sq_nonneg (m-g z)])
  rw [integral_sub' (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  unfold m at h
  linarith

theorem fiber_fourth_le {g : ℝ → ℝ} (hg : MemLp g 2 standardG)
    (h4 : Integrable (fun z => g z^4) standardG) :
    fiberMass g ^ 4 ≤ ∫ z, g z^4 ∂standardG := by
  have h := fiber_square_le (hg.integrable (by norm_num)) hg.integrable_sq
  have h4' : Integrable (fun z => (g z^2)^2) standardG := by
    simpa only [← pow_mul] using h4
  have k := fiber_square_le hg.integrable_sq h4'
  have e (z : ℝ) : (g z^2)^2 = g z^4 := by ring
  simp_rw [e] at k
  unfold fiberMass
  exact (show (∫ z, g z ∂standardG)^4 = ((∫ z, g z ∂standardG)^2)^2 by ring).trans_le
    ((pow_le_pow_left₀ (sq_nonneg _) h 2).trans k)

theorem marginal_fourth_le {a : Ω × ℝ → ℝ} (ha : MemLp a 2 (P.prod standardG))
    (h4 : Integrable (fun z => a z ^ 4) (P.prod standardG)) :
    Integrable (marginalA a) P ∧
    (∫ z, marginalA a z ∂P) ≤ ∫ z, a z^4 ∂P.prod standardG := by
  have h : marginalA a ≤ᵐ[P] (fun z => ∫ h, a (z,h)^4 ∂standardG) := by
    filter_upwards [fiber_lp_ae ha,h4.prod_right_ae] with z hz h4z
    exact fiber_fourth_le hz h4z
  have hi : Integrable (marginalA a) P := by
    apply h4.integral_prod_left.mono'
    · exact (ha.aestronglyMeasurable.integral_prod_right'.aemeasurable.pow_const 4).aestronglyMeasurable
    · filter_upwards [h] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ marginalA a z from by
        unfold marginalA; positivity)]
      exact hz
  exact ⟨hi,(integral_mono_ae hi h4.integral_prod_left h).trans_eq (integral_prod _ h4).symm⟩

end
end V8.RealModel
