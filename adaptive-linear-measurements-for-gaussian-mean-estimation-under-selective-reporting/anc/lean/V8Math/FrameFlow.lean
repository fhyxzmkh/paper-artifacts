import V8Math.FrameBalance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] (B : κ → ι → ℝ) (u : ι → HeatDatum)

variable [Fintype ι]

def frameSpeed (t : ℝ) (x : κ → ℝ) :=
  frameProduct B u (t,x)*(Real.sin t * ∑ i, frameT B u i (t,x))

def frameMean (t : ℝ) := ∫ x, frameProduct B u (t,x) ∂gaussianRows κ

theorem frameSpeed_control : ParamControl (gaussianRows κ) (frameSpeed B u) := by
  have h := ParamControl.sum (u := fun i t x => frameT B u i (t,x)) (frameT_control B u)
  exact (h.mul_left (G := fun t (_ : κ → ℝ) => Real.sin t)
    (bound_sin.comp (Prod.fst : ℝ × (κ → ℝ) → ℝ))).mul_left
      (G := fun t x => frameProduct B u (t,x)) (frameProduct_bound B u)

theorem frameSpeed_meas (t : ℝ) : Measurable (frameSpeed B u t) := by
  have hc : Continuous (fun x : κ → ℝ => (t,x)) := continuous_const.prodMk continuous_id
  exact (((frameProduct_cont B u).comp hc).mul (continuous_const.mul
    (continuous_finsetSum Finset.univ (fun i _ => (frameT_cont B u i).comp hc)))).measurable

theorem frameMean_deriv (t : ℝ) : HasDerivAt (frameMean B u)
    (∫ x, frameSpeed B u t x ∂gaussianRows κ) t :=
  controlled_deriv (F := fun t x => frameProduct B u (t,x))
    (.of_bound (frameProduct_bound B u)) (frameSpeed_control B u)
    (fun _ => ((frameProduct_cont B u).comp (continuous_const.prodMk continuous_id)).measurable)
    (frameSpeed_meas B u) (fun r x => frameProduct_time B u x r) t

theorem frameSpeed_gap (x : κ → ℝ) (t : ℝ) :
    frameSpeed B u t x - Real.sin t*(∑ i, frameBalance B u i (t,x)) =
      Real.sin t*Real.cos t*frameProduct B u (t,x) *
        (∑ i, (frameD B u i (t,x)^2-frameD B u i (t,x)*frameGram B u i (t,x))) := by
  unfold frameSpeed
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [frameBalance,frameSlope,frameFlux,frameT]
  ring

theorem frameSpeed_nonneg (ho : OrthoRows B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/2)) :
    0 ≤ ∫ x, frameSpeed B u t x ∂gaussianRows κ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  have hle (x : κ → ℝ) :
      Real.sin t*(∑ i, frameBalance B u i (t,x)) ≤ frameSpeed B u t x := by
    rw [← sub_nonneg,frameSpeed_gap]
    exact mul_nonneg (mul_nonneg (mul_nonneg hs hc) (Real.exp_pos _).le)
      (gram_gap_nonneg ho (fun i => frameD B u i (t,x)))
  have hi := integrable_finsetSum Finset.univ (f := fun i x => frameBalance B u i (t,x))
    (fun i _ => (frameBalance_integral B u i t).1)
  have h := integral_mono (hi.const_mul _) ((frameSpeed_control B u).integrable t
    (frameSpeed_meas B u t)) hle
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (frameBalance_integral B u i t).1)] at h
  simpa only [(fun i => (frameBalance_integral B u i t).2),Finset.sum_const_zero,mul_zero] using h

theorem frameMean_mono (ho : OrthoRows B) :
    MonotoneOn (frameMean B u) (Icc (0:ℝ) (π/2)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ => (frameMean_deriv B u t).continuousAt.continuousWithinAt)
    (fun t _ => (frameMean_deriv B u t).hasDerivWithinAt)
    (fun _ ht => frameSpeed_nonneg B u ho (interior_subset ht))

end
end V8.RealModel
