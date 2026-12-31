import V8Math.Residual

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def originalLoss (δ : (ι → ℝ) → ℝ) (t : ℝ) (r : (ι → ℝ) × ℝ) :=
  (δ (commonShift r.2 r.1) - priorLocation (t*capBiasUnit) r.2)^2

theorem signRisk_input {δ : (ι → ℝ) → ℝ} (hm : Measurable δ)
    (hb : ∀ y, δ y ∈ Icc (-1:ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    Integrable (originalLoss δ t) (signInput ι t) ∧
    (∫ r, originalLoss δ t r ∂signInput ι t) = signRisk t δ := by
  let _ := signSample_prob ι ht
  let _ := signInput_prob ι ht
  have hz : MemLp (fun r => r.2) 2 (signInput ι t) :=
    standardG_memLp.comp_measurePreserving (measurePreserving_snd (μ := signSample ι t))
  have hμ : MemLp (fun r => priorLocation (t*capBiasUnit) r.2) 2 (signInput ι t) := by
    unfold priorLocation
    simp only [div_eq_mul_inv,mul_comm _ (10:ℝ)⁻¹]
    exact (hz.const_mul _).add (memLp_const _)
  have hs : Measurable (fun r : (ι → ℝ) × ℝ => commonShift r.2 r.1) := by
    apply Measurable.of_eval
    intro i
    unfold commonShift
    fun_prop
  have hd : MemLp (fun r => δ (commonShift r.2 r.1)) 2 (signInput ι t) := by
    apply MemLp.of_bound (hm.comp hs).aestronglyMeasurable 1
    exact ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact abs_le.mpr (hb _)
  have hi : Integrable (originalLoss δ t) (signInput ι t) := (hd.sub hμ).integrable_sq
  exact ⟨hi,integral_prod_symm _ (μ := signSample ι t) (ν := standardG) hi⟩

def jointObservation (b : κ → ι → ℝ) (r : (ι → ℝ) × ℝ) :=
  (zValue b r.1 r.2,auxCoordinate b r)

theorem jointObservation_meas (b : κ → ι → ℝ) : Measurable (jointObservation b) := by
  have hi : Measurable (fun r : (ι → ℝ) × ℝ => appendReal r.1 r.2) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | none => exact measurable_snd
    | some i => exact (measurable_pi_apply i).comp measurable_fst
  have hrow (w : Option ι → ℝ) : Measurable (rowRead w) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).const_mul _
  exact (Measurable.of_eval fun j => (hrow (zRows b j)).comp hi).prodMk ((hrow (hRow b)).comp hi)

def commonScale (b : κ → ι → ℝ) (x : ℝ) := atten b / (10*(x*capBiasUnit))
def commonDecoder (b : κ → ι → ℝ) (x : ℝ) (δ : (κ → ℝ) → ℝ) (z : κ → ℝ) :=
  commonDecision b δ z / (x*capBiasUnit)

def signImprovement {Ω : Type} (s v : ℝ) (c : Ω → ℝ) (r : Ω × ℝ) :=
  2*c r.1*(s+v*r.2) - (c r.1)^2

theorem signImprovement_meas {Ω : Type} [MeasurableSpace Ω] (s v : ℝ) {c : Ω → ℝ}
    (hm : Measurable c) : Measurable (signImprovement s v c) := by
  unfold signImprovement
  fun_prop

theorem capSquare_pos {x : ℝ} (hx : 0 < x) : 0 < capSquare x :=
  mul_pos (pow_pos biasUnit_pos _) (pow_pos hx _)

theorem sign_improvement_identity (b : κ → ι → ℝ) (δ : (κ → ℝ) → ℝ)
    {x : ℝ} (hx : 0 < x) (s : ℝ) (r : (ι → ℝ) × ℝ) :
    signImprovement s (commonScale b x) (commonDecoder b x δ) (jointObservation b r) =
      ((residual b (s*x) r)^2 - originalLoss (fixedOutput b δ) (s*x) r) / capSquare x := by
  have hb := biasUnit_pos
  rw [originalLoss,common_residual_identity]
  simp only [signImprovement,commonScale,commonDecoder,jointObservation,capSquare,residual]
  field_simp
  ring

theorem sign_improvement_integral (b : κ → ι → ℝ) {δ : (κ → ℝ) → ℝ}
    (hm : Measurable δ) (hb : ∀ w, δ w ∈ Icc (-1:ℝ) 1)
    {x : ℝ} (hx : 0 < x) {s : ℝ} (ht : |s*x| ≤ 1) :
    let f := signImprovement s (commonScale b x) (commonDecoder b x δ) ∘ jointObservation b
    Integrable f (signInput ι (s*x)) ∧
    signRisk (s*x) (fixedOutput b δ) = (∫ r, (residual b (s*x) r)^2 ∂signInput ι (s*x)) -
      capSquare x * ∫ r, f r ∂signInput ι (s*x) := by
  obtain ⟨hi,he⟩ := signRisk_input (fixedOutput_meas b hm) (fun _ => hb _) ht
  have hr := (residual_lp b ht).integrable_sq
  dsimp only [Function.comp_def]
  simp_rw [sign_improvement_identity b δ hx s]
  refine ⟨(hr.sub hi).div_const _,?_⟩
  rw [integral_div,integral_sub hr hi,he,mul_div_cancel₀ _ (capSquare_pos hx).ne']
  ring

end
end V8.RealModel
