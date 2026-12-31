import V8Math.ProjectionClaim

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem zRow_marginal_error {b : κ → ι → ℝ} {t : ℝ}
    {L : (κ → ℝ) × ℝ → ℝ} {D : (κ → ℝ) → ℝ}
    (hL : ProjectedDensity (jointObservation b) (signInput ι t)
      ((gaussianRows κ).prod standardG) L)
    (hl : MemLp L 2 ((gaussianRows κ).prod standardG))
    (hd : ProjectedDensity (projectRows (zRows b)) (signInput ι t) (gaussianRows κ) D) :
    (∫ z, (marginalL L z - 1)^2 ∂gaussianRows κ) = ∫ z, (D z - 1)^2 ∂gaussianRows κ := by
  have h := projectedDensity_fst (jointObservation_meas b) hL hl
  rw [zRow_project] at h
  apply integral_congr_ae
  filter_upwards [projectedDensity_unique h hd] with z hz
  rw [hz]

theorem jointRow_density {b : κ → ι → ℝ} {t : ℝ} {L : (Option κ → ℝ) → ℝ}
    (hL : ProjectedDensity (projectRows (jointRows b)) (signInput ι t)
      (gaussianRows (Option κ)) L) :
    ProjectedDensity (jointObservation b) (signInput ι t) ((gaussianRows κ).prod standardG)
      (L ∘ (splitRow κ).symm) := by
  have h := projectedDensity_transfer (projectRows_meas _) hL _ (splitRow_preserving κ)
  rw [jointRow_split] at h
  exact h

theorem jointRow_fourth {A : (Option κ → ℝ) → ℝ} {x : ℝ}
    (hi : Integrable (fun z => A z^4) (gaussianRows (Option κ)))
    (hh : (∫ z, A z^4 ∂gaussianRows (Option κ)) ≤ 81) :
    let a := fun z => x*A ((splitRow κ).symm z)
    Integrable (fun z => a z^4) ((gaussianRows κ).prod standardG) ∧
    (∫ z, a z^4 ∂(gaussianRows κ).prod standardG) ≤ 81*x^4 := by
  have he := joinRow_preserving κ
  have hh' : Integrable (fun z => A ((splitRow κ).symm z)^4) ((gaussianRows κ).prod standardG) :=
    (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  dsimp only
  simp_rw [mul_pow]
  refine ⟨hh'.const_mul _,?_⟩
  rw [integral_const_mul,he.integral_comp' (fun z => A z^4),mul_comm (x^4)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem cap_fixed_bound_of_projection {x E M₀ M g : ℝ} {p : ℕ} (h : CapRange p E M₀ g)
    (hx : 0 < x) (he : x ≤ E) (hs : SamplingPrice x (Fintype.card ι) M)
    {b : κ → ι → ℝ} (ho : OrthoRows b) (hk : Fintype.card κ ≤ p)
    {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) (hb : ∀ w, δ w ∈ Icc (-1:ℝ) 1)
    (hj : ProjectionEstimates (jointRows b) x) (hz : ProjectionEstimates (zRows b) x) :
    capL p (Fintype.card ι) x M + 1/10^18 ≤ signAverage x (fixedOutput b δ) := by
  obtain ⟨L₁,L₂,A,d₁,d₂,_,i₁,i₂,ia,i4,_,_,r₁,r₂,r4⟩ := hj
  obtain ⟨D₁,D₂,_,e₁,e₂,_,_,_,_,_,c₁,c₂,_⟩ := hz
  have heq := joinRow_preserving κ
  have h₁ := jointRow_density d₁
  have h₂ := jointRow_density d₂
  have m₁ := i₁.comp_measurePreserving heq
  have m₂ := i₂.comp_measurePreserving heq
  have ma := (ia.comp_measurePreserving heq).const_mul x
  obtain ⟨hi,hr⟩ := jointRow_fourth (x := x) i4 r4
  apply cap_fixed_bound_of_moments h hx he hs ho hk hm hb h₁ h₂ m₁ m₂ ma hi _ _ _ _ hr
  · rw [zRow_marginal_error h₁ m₁ e₁]
    exact c₁
  · rw [zRow_marginal_error h₂ m₂ e₂]
    exact c₂
  · exact (heq.integral_comp' (fun z => (L₁ z-1-x*A z)^2)).trans_le r₁
  · exact (heq.integral_comp' (fun z => (L₂ z-1+x*A z)^2)).trans_le r₂

/-- This implication leaves precisely the analytic projection theorem as
    a prerequisite for the fixed-design side of the cap comparison. -/
theorem cap_lower_of_projection (hc : CapProjectionClaim) : CapLowerClaim := by
  apply cap_lower_from_orthogonal
  intro n p x E M g h hx he hs k hk b ho hl δ hm hb
  obtain ⟨_,hE,_,_,_,hp,_⟩ := capRange_conditions h
  have h0 : 0 < x := by linarith
  have hk' : (Fintype.card (Fin k):ℝ) ≤ 19 := by
    rw [Fintype.card_fin]
    exact_mod_cast hk.trans hp
  have hj : reportTrace (jointRows b) ≤ 19 := (jointRows_trace ho).trans_le hk'
  have hz : reportTrace (zRows b) ≤ 19 := by
    unfold reportTrace
    rw [zRows_trace ho]
    linarith [atten_sq_le b]
  have hu := he.trans hE
  have hJ := hc _ _ _ x (jointRows_ortho ho) (fun i => (projection_caps hl i).2) hj h0 hu
  have hZ := hc _ _ _ x (zRows_ortho ho) (fun i => (projection_caps hl i).1) hz h0 hu
  have heq : (Fintype.card (CapSite n):ℝ) = (n:ℝ)+48 := by rw [cap_card_site]; norm_cast
  rw [← heq] at hs ⊢
  exact cap_fixed_bound_of_projection h h0 he (range_price h h0 he hs) ho (by simpa using hk) hm hb hJ hZ

theorem cap_statement_of_projection (hu : CapUpperClaim) (hc : CapProjectionClaim) :
    CapStatement := cap_assemble hu (cap_lower_of_projection hc)

end
end V8.RealModel
