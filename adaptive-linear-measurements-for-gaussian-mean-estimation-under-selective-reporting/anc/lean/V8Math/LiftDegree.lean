import V8Math.SignalDegree

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

def liftDegree (ho : OrthoRows B) (t : ℝ) (j : ℕ) : ComplexL2 κ :=
  complexProject ho (degreeVector ι t j)

theorem likelihoodLift_expansion (ho : OrthoRows B) (t : ℝ) (ζ : ℂ) :
    likelihoodLift ho t ζ =
      ∑ j ∈ Finset.range (Fintype.card ι+1), ζ^j • liftDegree ho t j := by
  rw [likelihoodLift,projectedProduct,degreeVector_expansion,map_sum]
  simp only [map_smul,liftDegree]

theorem liftDegree_event (ho : OrthoRows B) (t : ℝ) (j : ℕ)
    {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, liftDegree ho t j z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, inputDegree t j (appendReal r.1 r.2) ∂signInput ι 0 := by
  let g := degreeVector ι t j
  have hp := appendReal_preserving ι
  rw [liftDegree,complexProject_integral ho _ hs]
  have h := setIntegral_map (μ := signInput ι 0) ((observeRows_meas B) hs)
    (Lp.stronglyMeasurable g).aestronglyMeasurable hp.aemeasurable
  rw [hp.map_eq] at h
  refine h.trans (integral_congr_ae ?_)
  exact ae_restrict_of_ae (hp.quasiMeasurePreserving.ae
    (inputDegree_lp (ι := ι) t j).coeFn_toLp)

theorem liftDegree_zero (ho : OrthoRows B) (t : ℝ) :
    liftDegree ho t 0 =ᵐ[gaussianRows κ] fun _ => (1:ℂ) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) (integrable_const _)
  intro s hs _
  have hp := projection_reference ho
  have h := setIntegral_map (μ := signInput ι 0) hs
    (f := fun _ => (1:ℂ)) aestronglyMeasurable_const hp.aemeasurable
  rw [hp.map_eq] at h
  rw [liftDegree_event ho _ _ hs]
  simp only [inputDegree_zero]
  exact h.symm

theorem liftDegree_zero_norm (ho : OrthoRows B) (t : ℝ) : ‖liftDegree ho t 0‖^2 = 1 := by
  rw [← complexLp_energy]
  have h := liftDegree_zero ho t
  have he : (fun x => ‖liftDegree ho t 0 x‖^2) =ᵐ[gaussianRows κ] fun _ => (1:ℝ) := by
    filter_upwards [h] with x hx
    rw [hx,norm_one,one_pow]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

def reportLinear (ho : OrthoRows B) (t : ℝ) :=
  reportProjection ho ((signalExcess_lp t).toLp _)

theorem liftDegree_one (ho : OrthoRows B) (t : ℝ) :
    liftDegree ho t 1 =ᵐ[gaussianRows κ] fun z => (reportLinear ho t z:ℂ) := by
  have hL : MemLp (fun z => (reportLinear ho t z:ℂ)) 2 (gaussianRows κ) :=
    (Lp.memLp (reportLinear ho t)).ofReal
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) (hL.integrable (by norm_num))
  intro s hs _
  rw [liftDegree_event ho _ _ hs,integral_complex_ofReal]
  unfold reportLinear
  rw [reportProjection_integral ho _ hs,← integral_complex_ofReal]
  simp only [inputDegree_one,appendReal,Complex.ofReal_sum]

end
end V8.RealModel
