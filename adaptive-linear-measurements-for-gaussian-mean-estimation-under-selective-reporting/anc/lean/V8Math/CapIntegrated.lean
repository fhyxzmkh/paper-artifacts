import V8Math.CapSampling

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def jointR (w f a : Ω × ℝ → ℝ) (z : Ω) :=
  fiberErr (fun h => w (z,h)) + ∫ h, (f (z,h) - a (z,h))^2 ∂standardG

def marginalD (w f : Ω × ℝ → ℝ) (z : Ω) :=
  fiberMass (fun h => f (z,h))^2 + (1 - fiberMass (fun h => w (z,h)))^2

def marginalA (a : Ω × ℝ → ℝ) (z : Ω) := fiberMass (fun h => a (z,h))^4

def decoderGain (w f : Ω × ℝ → ℝ) (c : Ω → ℝ) (v : ℝ) (z : Ω) :=
  2*c z * (fiberMass (fun h => f (z,h)) + v*fiberFirst (fun h => w (z,h))) -
  fiberMass (fun h => w (z,h))*c z^2

theorem fiber_lp_ae {w : Ω × ℝ → ℝ} (hw : MemLp w 2 (P.prod standardG)) :
    ∀ᵐ z ∂P, MemLp (fun h => w (z,h)) 2 standardG := by
  have h1 := hw.integrable (by norm_num : (1:ENNReal) ≤ 2)
  filter_upwards [h1.prod_right_ae, hw.integrable_sq.prod_right_ae] with z h h2
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr h2

theorem jointR_integral {w f a : Ω × ℝ → ℝ}
    (hw : MemLp w 2 (P.prod standardG)) (hf : MemLp f 2 (P.prod standardG))
    (ha : MemLp a 2 (P.prod standardG)) :
    Integrable (jointR w f a) P ∧
    (∫ z, jointR w f a z ∂P) =
      ((∫ z, (w z-1)^2 ∂P.prod standardG) + ∫ z, (f z-a z)^2 ∂P.prod standardG) := by
  have h1 : Integrable (fun z => (w z-1)^2) (P.prod standardG) :=
    (hw.sub (memLp_const 1)).integrable_sq
  have h2 : Integrable (fun z => (f z-a z)^2) (P.prod standardG) :=
    (hf.sub ha).integrable_sq
  refine ⟨h1.integral_prod_left.add h2.integral_prod_left,?_⟩
  unfold jointR fiberErr
  rw [integral_add h1.integral_prod_left h2.integral_prod_left,
      integral_prod _ h1,integral_prod _ h2]

/-- A bound on the expected reduction of normalized quadratic error from
    an arbitrary decision function of the observed coordinates. All
    auxiliary-coordinate integrations are against an actual Gaussian law. -/
theorem integrated_decoder_bound {w f a : Ω × ℝ → ℝ} {c : Ω → ℝ}
    (hw : MemLp w 2 (P.prod standardG)) (hf : MemLp f 2 (P.prod standardG))
    (ha : MemLp a 2 (P.prod standardG))
    (hn : ∀ᵐ z ∂P.prod standardG, |f z| ≤ w z)
    (hd : Integrable (marginalD w f) P) (hi : Integrable (marginalA a) P)
    {x t v : ℝ} (hx : 0 < x) (he : x ≤ 0.01) (ht : 1 ≤ t)
    (hc : Integrable (decoderGain w f c v) P) :
    (∫ z, decoderGain w f c v z ∂P) ≤
      predGain x v t (∫ z, marginalD w f z ∂P)
        ((∫ z, (w z-1)^2 ∂P.prod standardG) + ∫ z, (f z-a z)^2 ∂P.prod standardG)
        (∫ z, marginalA a z ∂P) := by
  obtain ⟨hr,eq⟩ := jointR_integral hw hf ha
  obtain ⟨hp,ep⟩ := integral_predGain x v t hd hr hi
  rw [← eq,← ep]
  apply integral_mono_ae hc hp
  filter_upwards [fiber_lp_ae hw, fiber_lp_ae hf, fiber_lp_ae ha,
    Measure.ae_ae_of_ae_prod hn] with z hw' hf' ha' hn'
  exact fiber_decoder_bound hw' hf' ha' hn' hx he ht (c z) v

/-- From joint and marginal moment bounds to the finite lower expression.
    This lemma does not assert that the specific projected likelihoods have
    the required moments. That is the separate projection problem. -/
theorem cap_likelihood_comparison {N x E M₀ M g v : ℝ} {p : ℕ}
    (h : CapRange p E M₀ g) (hx : 0 < x) (he : x ≤ E) (hn : 0 ≤ N) (hs : SamplingPrice x N M)
    (hv : 1 ≤ capSquare x * (N+100)*v^2) (hl : 100*capSquare x*v^2 ≤ 1)
    {w f a : Ω × ℝ → ℝ} {c : Ω → ℝ}
    (hw : MemLp w 2 (P.prod standardG)) (hf : MemLp f 2 (P.prod standardG))
    (ha : MemLp a 2 (P.prod standardG))
    (hnn : ∀ᵐ z ∂P.prod standardG, |f z| ≤ w z)
    (hd : Integrable (marginalD w f) P) (hi : Integrable (marginalA a) P)
    (hc : Integrable (decoderGain w f c v) P)
    (hD : (∫ z, marginalD w f z ∂P) ≤
      (1+capPert x)^(((p-1:ℕ):ℝ)+100*capSquare x*v^2) - 1)
    (hR : ((∫ z, (w z-1)^2 ∂P.prod standardG) +
      ∫ z, (f z-a z)^2 ∂P.prod standardG) ≤ 64*x^4)
    (hA : (∫ z, marginalA a z ∂P) ≤ 81*x^4) :
    capL p N x M + 1/10^18 ≤ capSquare x *
      (1+(1-capSquare x)*v^2 - ∫ z, decoderGain w f c v z ∂P) := by
  obtain ⟨_,hE,_,_,_,hp,_⟩ := capRange_conditions h
  have hl0 : 0 ≤ 100*capSquare x*v^2 := by unfold capSquare; positivity
  have bd := hD.trans (cap_projected_price hx (he.trans hE) hp hl0 hl le_rfl)
  have ga := integrated_decoder_bound hw hf ha hnn hd hi hx (he.trans hE)
    hs.weight hc
  apply (cap_loss_algebra h hx he hn hs hv hl bd hR hA).trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ga _) (by unfold capSquare; positivity)

end
end V8.RealModel
