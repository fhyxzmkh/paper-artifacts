import V8Math.SignPrior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fixedOutput (a : κ → ι → ℝ) (δ : (κ → ℝ) → ℝ) (y : ι → ℝ) :=
  δ fun j => rowRead (a j) y

omit [Fintype κ] in
theorem fixedOutput_meas (a : κ → ι → ℝ) {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) :
    Measurable (fixedOutput a δ) := by
  apply hm.comp
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply i).const_mul _

theorem fixed_plan_representation {seed : QuerySeed} {d : LinearPlan ι κ seed.space}
    (hd : AllowedPlan HalfCap false d) (s : seed.space) :
    HalfCap (d.first s) ∧ ∃ δ : (κ → ℝ) → ℝ, Measurable δ ∧ (∀ a, δ a ∈ Icc (-1:ℝ) 1) ∧
      (fun y => planOutput d (s,y)) = fixedOutput (d.first s) δ := by
  have hn := hd.2 rfl s
  have he (y : ι → ℝ) : nextRows d (s,y) = 0 := hn _
  constructor
  · have hr : realizedRows d (s,0) = d.first s := by
      ext j i
      simp [realizedRows,he]
    exact hr ▸ hd.1 (s,0)
  · refine ⟨fun a => clipLocation (d.decode (s,a,0)),?_,fun _ => clipLocation_mem _,?_⟩
    · exact measurable_const.max ((d.mdecode.comp (measurable_const.prodMk
        (measurable_id.prodMk measurable_const))).min measurable_const)
    · funext y
      have hzero : secondAnswers d (s,y) = 0 := by
        ext j
        simp [secondAnswers,he,rowRead]
      rw [planOutput,hzero]
      rfl

/-- The fair sign is drawn once, before the entire sample and independently
    of the seed. Each risk uses the same decision rule. -/
def signAverage (x : ℝ) (δ : (ι → ℝ) → ℝ) := (signRisk x δ + signRisk (-x) δ)/2

theorem sign_minimax_lower {x L : ℝ} (hx : 0 ≤ x) (he : x ≤ 0.01)
    (h : ∀ a : κ → ι → ℝ, HalfCap a → ∀ δ : (κ → ℝ) → ℝ, Measurable δ →
      (∀ b, δ b ∈ Icc (-1:ℝ) 1) → L + 1/10^18 ≤ signAverage x (fixedOutput a δ)) :
    L ≤ linearMinimax (HalfCap (ι := ι) (κ := κ)) false x := by
  apply le_csInf (planRisks_nonempty (halfCap_zero ι κ) false x)
  rintro _ ⟨seed,d,hd,rfl⟩
  obtain ⟨i₁,h₁⟩ := sign_seeded_integral seed d (le_of_eq (abs_of_nonneg hx)) he
  obtain ⟨i₂,h₂⟩ := sign_seeded_integral seed d
    (show |-x| ≤ x by rw [abs_neg,abs_of_nonneg hx]) he
  have hsum := integral_mono (integrable_const (μ := seed.law) (2*(L+1/10^18))) (i₁.add i₂)
    (fun s => by
      obtain ⟨ha,δ,hm,hb,eq⟩ := fixed_plan_representation (d := d) (seed := seed) hd s
      have hl := h (d.first s) ha δ hm hb
      unfold signAverage at hl
      simp only [Pi.add_apply,eq]
      linarith)
  rw [integral_add' i₁ i₂,integral_const,probReal_univ,one_smul] at hsum
  linarith

theorem cap_lower_from_sign
    (h : ∀ (n p : ℕ) (x E M g : ℝ), CapRange p E M g →
      0.001 ≤ x → x ≤ E → M ≤ (n+48:ℝ)*x^2 →
      ∀ a : Fin p → CapSite n → ℝ, HalfCap a → ∀ δ : (Fin p → ℝ) → ℝ, Measurable δ →
      (∀ b, δ b ∈ Icc (-1:ℝ) 1) →
      capL p (n+48) x M + 1/10^18 ≤ signAverage x (fixedOutput a δ)) :
    CapLowerClaim := by
  intro n p x E M g hr hx he hn
  exact sign_minimax_lower (by linarith : 0 ≤ x) (he.trans (capRange_conditions hr).2.1)
    (h n p x E M g hr hx he hn)

end
end V8.RealModel
