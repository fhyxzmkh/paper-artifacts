import V8Math.CapPrediction
import V8Math.UniformMoments

open MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace V8.RealModel
noncomputable section

abbrev standardG : Measure ℝ := gaussianReal 0 1

theorem standardG_memLp : MemLp (fun h : ℝ => h) 2 standardG :=
  memLp_id_gaussianReal' 2 (by norm_num)

theorem standardG_second : (∫ h, h^2 ∂standardG) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] using hv

theorem standardG_tilt (t : ℝ) :
    Integrable (fun h => Real.exp (t*h-t^2/2)) standardG ∧
    (∫ h, Real.exp (t*h-t^2/2) ∂standardG) = 1 := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have e : (∫ x, Real.exp (t*x) ∂standardG) = Real.exp (t^2/2) := by
    simpa [mgf,standardG] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [Real.exp_sub]
  refine ⟨h.div_const _,?_⟩
  rw [integral_div,e,div_self (Real.exp_pos _).ne']

theorem density_fenchel {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    z*a ≤ (a-1)^2 + Real.exp z - 1 := by
  rcases ha.eq_or_lt with e|h
  · subst a
    linarith [Real.exp_pos z]
  · have hk := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z - Real.log a)) ha
    rw [Real.exp_sub,Real.exp_log h,div_mul_cancel₀ _ h.ne'] at hk
    linarith only [hk,mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h) ha]

def fiberFirst (w : ℝ → ℝ) : ℝ := ∫ h, h*w h ∂standardG
def fiberMass (w : ℝ → ℝ) : ℝ := ∫ h, w h ∂standardG
def fiberErr (w : ℝ → ℝ) : ℝ := ∫ h, (w h-1)^2 ∂standardG

theorem fiber_tilt_test {w : ℝ → ℝ} (hw : MemLp w 2 standardG)
    (hpos : 0 ≤ᵐ[standardG] w) (t : ℝ) :
    t*fiberFirst w - t^2/2*fiberMass w ≤ fiberErr w := by
  have he : Integrable (fun h => (w h - 1)^2) standardG :=
    (hw.sub (memLp_const 1)).integrable_sq
  have hw' := hw.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hn : Integrable (fun h => h*w h) standardG := standardG_memLp.integrable_mul hw
  obtain ⟨ht,ht'⟩ := standardG_tilt t
  have hm : (fun h => t*(h*w h) - t^2/2*w h) ≤ᵐ[standardG]
      (fun h => (w h-1)^2 + Real.exp (t*h-t^2/2) - 1) := by
    filter_upwards [hpos] with h hp
    rw [← mul_assoc,← sub_mul]
    exact density_fenchel hp _
  have hb := integral_mono_ae ((hn.const_mul t).sub (hw'.const_mul (t^2/2)))
    ((he.add ht).sub (integrable_const 1)) hm
  rw [integral_sub' (hn.const_mul t) (hw'.const_mul (t^2/2)), integral_const_mul,
    integral_const_mul,integral_sub' (he.add ht) (integrable_const 1),integral_add' he ht,ht'] at hb
  simpa [fiberMass,fiberFirst,fiberErr] using hb

/-- Entropy step of Appendix C derived directly from the Gaussian exponential
    moment. No normalization of w and no positive lower bound on it are needed. -/
theorem fiber_entropy {w : ℝ → ℝ} (hw : MemLp w 2 standardG)
    (hpos : 0 ≤ᵐ[standardG] w) :
    (fiberFirst w)^2 ≤ 2 * fiberMass w * fiberErr w := by
  have h0 : 0 ≤ fiberMass w := integral_nonneg_of_ae hpos
  rcases h0.eq_or_lt with e|hm
  · by_cases hn : fiberFirst w = 0
    · rw [← e,hn]
      norm_num
    have test := fiber_tilt_test hw hpos ((fiberErr w+1)/fiberFirst w)
    rw [← e,div_mul_cancel₀ _ hn] at test
    linarith
  · have test := fiber_tilt_test hw hpos (fiberFirst w/fiberMass w)
    field_simp at test
    linarith only [test]

/-- Orthogonality against 1 and h on the standard Gaussian auxiliary fiber. -/
theorem fiber_bessel {w : ℝ → ℝ} (hw : MemLp w 2 standardG) :
    (1-fiberMass w)^2 + fiberFirst w^2 ≤ fiberErr w := by
  let d := fiberMass w - 1
  let n := fiberFirst w
  have he : Integrable (fun h => (w h - 1)^2) standardG :=
    (hw.sub (memLp_const 1)).integrable_sq
  have hw' := hw.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hn : Integrable (fun h => h*w h) standardG := standardG_memLp.integrable_mul hw
  have hi := standardG_memLp.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hi2 := standardG_memLp.integrable_sq
  have hm : (fun h => 2*d*w h + 2*n*(h*w h) - (2+2*d)*n*h -
      n^2*h^2 - (2*d+d^2)) ≤ᵐ[standardG] (fun h => (w h-1)^2) := by
    exact ae_of_all _ fun h => by linarith only [sq_nonneg (w h-1-d-n*h)]
  have h₁ := (hw'.const_mul (2*d)).add (hn.const_mul (2*n))
  have h₂ := h₁.sub (hi.const_mul ((2+2*d)*n))
  have h₃ := h₂.sub (hi2.const_mul (n^2))
  have hb := integral_mono_ae (h₃.sub (integrable_const (2*d+d^2))) he hm
  rw [integral_sub' h₃ (integrable_const _),integral_sub' h₂ (hi2.const_mul _),
    integral_sub' h₁ (hi.const_mul _),integral_add' (hw'.const_mul _) (hn.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_id_gaussianReal,standardG_second,integral_const,probReal_univ,one_smul] at hb
  unfold d n fiberMass fiberFirst at hb
  unfold fiberMass fiberFirst fiberErr
  linarith only [hb]

theorem fiber_pair_projection {w f a : ℝ → ℝ} (hw : MemLp w 2 standardG)
    (hf : MemLp f 2 standardG) (ha : MemLp a 2 standardG) :
    (1-fiberMass w)^2 + (fiberMass f-fiberMass a)^2 + fiberFirst w^2 ≤
      fiberErr w + ∫ h, (f h-a h)^2 ∂standardG := by
  have hb := fiber_bessel hw
  have hfa := fiber_bessel ((hf.sub ha).add (memLp_const (1:ℝ)))
  have em : fiberMass (f-a+fun _ => 1) = fiberMass f - fiberMass a + 1 := by
    have hf' := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
    have ha' := ha.integrable (by norm_num : (1:ENNReal) ≤ 2)
    unfold fiberMass
    rw [integral_add' (hf'.sub ha') (integrable_const 1),integral_sub' hf' ha',
       integral_const,probReal_univ,one_smul]
  have er : fiberErr (f-a+fun _ => 1) = ∫ h, (f h-a h)^2 ∂standardG := by
    simp [fiberErr]
  rw [em,er] at hfa
  linarith only [hb,hfa,sq_nonneg (fiberFirst (f-a+fun _ => 1))]

/-- Integrated estimates on the auxiliary axis, for an actual pair of
    nonnegative likelihoods w+f and w-f. The residual is split orthogonally
    on this axis, preserving the term used for predicting the common shift. -/
theorem fiber_decoder_bound {w f a : ℝ → ℝ} (hw : MemLp w 2 standardG)
    (hf : MemLp f 2 standardG) (ha : MemLp a 2 standardG)
    (hp : ∀ᵐ h ∂standardG, |f h| ≤ w h) {ε t : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 0.01) (ht : 1 ≤ t) (c v : ℝ) :
    2*c*(fiberMass f + v*fiberFirst w) - fiberMass w*c^2 ≤
      predGain ε v t (fiberMass f^2 + (1-fiberMass w)^2)
        (fiberErr w + ∫ h, (f h-a h)^2 ∂standardG) (fiberMass a^4) := by
  have hpos : 0 ≤ᵐ[standardG] w :=
    hp.mono fun _ h => (abs_nonneg _).trans h
  have habs : |fiberMass f| ≤ fiberMass w := by
    unfold fiberMass
    have hf' := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
    have hw' := hw.integrable (by norm_num : (1:ENNReal) ≤ 2)
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm f).trans
    simpa only [Real.norm_eq_abs] using integral_mono_ae hf'.abs hw' hp
  have hm : 0 ≤ fiberMass w := integral_nonneg_of_ae hpos
  apply joint_prediction_point hm habs (fiber_pair_projection hw hf ha) _ hε hε' ht c v
  exact (fiber_entropy hw hpos).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (integral_nonneg fun h => sq_nonneg (f h-a h))) (by positivity))

end
end V8.RealModel
