import V8Math.OURead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

def ouGap (t : ℝ) :=
  ouEntropy B u t - (∑ i, leverage B i*scalarEntropy (u i) t) +
    Real.sin t^2/2*vectorEnergy (ouMeans u)

def ouGapSpeed (t : ℝ) :=
  Real.sin t*Real.cos t * (vectorEnergy (ouMeans u)+
    (∑ i, leverage B i*scalarInfo (u i) t)-ouInformation B u t)

theorem ouGap_deriv (t : ℝ) : HasDerivAt (ouGap B u) (ouGapSpeed B u t) t := by
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => leverage B i*scalarEntropy (u i) t)
    (fun i _ => (scalar_deBruijn (u i) t).const_mul (leverage B i))
  have h₂ := (((Real.hasDerivAt_sin t).pow 2).div_const 2).mul_const (vectorEnergy (ouMeans u))
  have hh := ((ou_deBruijn B u t).sub h₁).add h₂
  have he : (∑ i, leverage B i * (-(Real.sin t*Real.cos t) * scalarInfo (u i) t)) =
      -(Real.sin t*Real.cos t)*(∑ i, leverage B i*scalarInfo (u i) t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hh
  convert hh using 1
  · rfl
  · unfold ouGapSpeed
    ring

theorem ouGap_mono (ho : OrthoRows B) (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1) :
    MonotoneOn (ouGap B u) (Icc (0:ℝ) (π/2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ => (ouGap_deriv B u t).continuousAt.continuousWithinAt)
    (fun t _ => (ouGap_deriv B u t).hasDerivWithinAt) ?_
  intro t ht
  have h : t ∈ Icc (0:ℝ) (π/2) := interior_subset ht
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [h.1,pi_pos],h.2⟩)
  exact mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (ouInformation_le_sum hu ho t))

theorem ou_entropy_comparison (ho : OrthoRows B)
    (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1) :
    ouEntropy B u 0 ≤ (∑ i, leverage B i*(∫ x, (u i).f x*Real.log ((u i).f x) ∂standardG))+
      (∑ i, scalarMean (u i)^2)/2 := by
  have hp : 0 ≤ π/2 := by positivity
  have hh := ouGap_mono B u ho hu ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩ hp
  simp only [ouGap,scalarEntropy_initial,Real.sin_zero,Real.sin_pi_div_two,
    ouEntropy_final B hu,fun i => scalarEntropy_final (u i) (hu i),mul_zero,
    Finset.sum_const_zero,vectorEnergy_eq,ouMeans] at hh
  linarith

end
end V8.RealModel
