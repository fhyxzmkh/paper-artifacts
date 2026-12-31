import V8Math.ProjectedDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def averagedGain (L₁ L₂ : Ω × ℝ → ℝ) (c : Ω → ℝ) (v : ℝ) (r : Ω × ℝ) :=
  (signImprovement 1 v c r * L₁ r + signImprovement (-1) v c r * L₂ r) / 2

omit [MeasurableSpace Ω] in
theorem fiber_averagedGain {L₁ L₂ : Ω × ℝ → ℝ} {c : Ω → ℝ} {v : ℝ} (z : Ω)
    (hw : MemLp (fun h => commonHalf L₁ L₂ (z,h)) 2 standardG)
    (hf : MemLp (fun h => signedHalf L₁ L₂ (z,h)) 2 standardG) :
    (∫ h, averagedGain L₁ L₂ c v (z,h) ∂standardG) =
      decoderGain (commonHalf L₁ L₂) (signedHalf L₁ L₂) c v z := by
  let w := fun h => commonHalf L₁ L₂ (z,h)
  let f := fun h => signedHalf L₁ L₂ (z,h)
  have iw : Integrable w standardG := hw.integrable (by norm_num)
  have iF : Integrable f standardG := hf.integrable (by norm_num)
  have ih : Integrable (fun h => h*w h) standardG := standardG_memLp.integrable_mul hw
  have isum : Integrable (fun h => f h + v*(h*w h)) standardG := iF.add (ih.const_mul _)
  have e (h : ℝ) : averagedGain L₁ L₂ c v (z,h) =
      2*c z*(f h + v*(h*w h)) - w h*(c z)^2 := by
    simp only [averagedGain,signImprovement,f,w,signedHalf,commonHalf]
    ring
  simp_rw [e]
  rw [integral_sub (isum.const_mul _) (iw.mul_const _),integral_const_mul,integral_mul_const,
    integral_add iF (ih.const_mul _),integral_const_mul]
  rfl

theorem expected_averagedGain {L₁ L₂ : Ω × ℝ → ℝ} {c : Ω → ℝ} {v : ℝ}
    (hl₁ : MemLp L₁ 2 (P.prod standardG)) (hl₂ : MemLp L₂ 2 (P.prod standardG))
    (hi₁ : Integrable (fun z => signImprovement 1 v c z * L₁ z) (P.prod standardG))
    (hi₂ : Integrable (fun z => signImprovement (-1) v c z * L₂ z) (P.prod standardG)) :
    Integrable (decoderGain (commonHalf L₁ L₂) (signedHalf L₁ L₂) c v) P ∧
    (∫ z, decoderGain (commonHalf L₁ L₂) (signedHalf L₁ L₂) c v z ∂P) =
      ((∫ z, signImprovement 1 v c z * L₁ z ∂P.prod standardG) +
       (∫ z, signImprovement (-1) v c z * L₂ z ∂P.prod standardG))/2 := by
  obtain ⟨hw,hf⟩ := half_memLp hl₁ hl₂
  have hi : Integrable (averagedGain L₁ L₂ c v) (P.prod standardG) :=
    (hi₁.add hi₂).div_const _
  have he : (fun z => ∫ h, averagedGain L₁ L₂ c v (z,h) ∂standardG) =ᵐ[P]
      decoderGain (commonHalf L₁ L₂) (signedHalf L₁ L₂) c v := by
    filter_upwards [fiber_lp_ae hw,fiber_lp_ae hf] with z h1 h2
    exact fiber_averagedGain z h1 h2
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  refine (integral_congr_ae he.symm).trans ((integral_prod _ hi).symm.trans ?_)
  unfold averagedGain
  rw [integral_div,integral_add hi₁ hi₂]

end
end V8.RealModel
