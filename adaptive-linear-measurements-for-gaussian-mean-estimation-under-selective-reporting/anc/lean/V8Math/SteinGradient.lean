import V8Math.SteinContraction

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b : (J → ℝ) → ℝ} {G : J → (J → ℝ) → ℝ}

def PosteriorGradient (r : RampDuo I) (d : ℝ) (B : J → I → ℝ) (b : (J → ℝ) → ℝ)
    (G : J → (J → ℝ) → ℝ) :=
  ∀ j, ConditionalView (steinRead B) (r.law d)
    (fun x => (fairSign x-b (steinRead B x))*r.rate d (B j) x) (G j) ∧ UniformBound (G j)

omit [Fintype J] in
theorem gradient_exists (hd : 0 < d) (h : ConditionalView (steinRead B) (r.law d) fairSign b)
    (hb : UniformBound b) : ∃ G, PosteriorGradient r d B b G := by
  have he (j : J) := conditionalView_bounded (steinRead_meas B)
    ((fairSign_meas.sub (h.1.comp (steinRead_meas B))).mul (r.rate_meas d (B j)))
    ((fairSign_bound.sub (hb.comp (steinRead B))).mul (r.rate_bound hd (B j))) (r.law d)
  choose G hG using he
  exact ⟨G,hG⟩

omit [Fintype J] in
theorem PosteriorGradient.energy (hG : PosteriorGradient r d B b G) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b) (j : J) :
    (∫ x, G j (steinRead B x)^2 ∂r.law d) ≤ ∫ x, r.rate d (B j) x^2 ∂r.law d :=
  posterior_contraction (steinRead_meas B) h hb (r.rate_meas d _) (r.rate_bound hd _) (hG j).1 (hG j).2

theorem RampDuo.rate_mix (r : RampDuo I) (d : ℝ) (B : J → I → ℝ)
    (u : J → ℝ) (x : Bool × (I → ℝ)) :
    r.rate d (rowMix B u) x = ∑ j, u j*r.rate d (B j) x := by
  let w := fun i => r.score d i x
  exact rowRead_mix B u w

omit [Fintype J] in
theorem PosteriorGradient.test_kernel (hG : PosteriorGradient r d B b G) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (i : I) {g : (J → ℝ) → ℝ} (hg : ConditionalView (steinRead B) (r.law d) (r.kernel d i) g)
    (bg : UniformBound g) (j : J) :
    (∫ x, (fairSign x-b (steinRead B x))*g (steinRead B x)*r.rate d (B j) x ∂r.law d) =
    ∫ x, G j (steinRead B x)*r.kernel d i x ∂r.law d := by
  have mt := steinRead_meas B
  have h₁ := (hG j).1.test mt
    ((fairSign_meas.sub (h.1.comp mt)).mul (r.rate_meas d _))
    ((fairSign_bound.sub (hb.comp (steinRead B))).mul (r.rate_bound hd _)) hg.1
    ((bg.comp (steinRead B)).integrable (hg.1.comp mt))
  have h₂ := hg.test mt (r.kernel_meas d i) (r.kernel_bound hd i) (hG j).1.1
    (((hG j).2.comp (steinRead B)).integrable ((hG j).1.1.comp mt))
  refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ h₂.symm))
  · exact integral_congr_ae (ae_of_all _ fun x => by dsimp only;ring)
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

end
end V8.RealModel
