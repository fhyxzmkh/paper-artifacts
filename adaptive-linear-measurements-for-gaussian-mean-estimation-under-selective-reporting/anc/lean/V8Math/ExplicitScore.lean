import V8Math.ScoreTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def projectedTerm (B : κ → ι → ℝ) (i : ι) (z : κ → ℝ) :=
  capBiasUnit*rowRead (readColumn B i) z -
    oddGaussianTail (rowRead (readColumn B i) z / leftoverSd B i)

def projectedSum (B : κ → Option ι → ℝ) (z : κ → ℝ) :=
  ∑ i, projectedTerm B (some i) z

omit [Fintype ι] in
theorem projectedTerm_meas (B : κ → ι → ℝ) (i : ι) : Measurable (projectedTerm B i) := by
  have h : Measurable (rowRead (readColumn B i)) := by
    apply Finset.measurable_sum
    intro j _
    exact (measurable_pi_apply j).const_mul _
  exact (h.const_mul _).sub (oddGaussianTail_meas.comp (h.div_const _))

theorem score_input_int (i : ι) :
    Integrable (fun r => rawSignScore (r.1 i)) (signInput ι 0) := by
  rw [signInput_zero]
  have h := rawSignScore_lp.comp_measurePreserving
    ((measurePreserving_eval (fun _ : ι => standardG) i).comp (measurePreserving_fst (ν := standardG)))
  exact h.integrable (by norm_num)

theorem independent_axis_integral {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure α}
    {T : α → Ω} {g : α → ℝ} {F : Ω × ℝ → ℝ} {A : Ω → ℝ} {f : α → ℝ}
    (ht : MeasurePreserving (fun r => (T r,g r)) Q (P.prod standardG))
    (hm : Measurable F) (hf : Integrable f Q)
    (h : ∀ r, F (T r,g r) = f r) (ha : ∀ z, (∫ y, F (z,y) ∂standardG) = A z) :
    Integrable A P ∧ ∀ s : Set Ω, MeasurableSet s →
      (∫ z in s, A z ∂P) = ∫ r in T ⁻¹' s, f r ∂Q := by
  have hj : Integrable F (P.prod standardG) := by
    apply (ht.integrable_comp hm.aestronglyMeasurable).mp
    exact hf.congr (ae_of_all _ fun r => (h r).symm)
  constructor
  · exact hj.integral_prod_left.congr (ae_of_all _ ha)
  · intro s ms
    have hx := setIntegral_prod F (μ := P) (ν := standardG)
      (s := s) (t := Set.univ) hj.integrableOn
    simp_rw [Measure.restrict_univ,ha] at hx
    rw [← hx,← ht.map_eq,setIntegral_map (ms.prod MeasurableSet.univ)
      hm.aestronglyMeasurable ht.aemeasurable]
    have hset : (fun r => (T r,g r)) ⁻¹' (s ×ˢ Set.univ) = T ⁻¹' s := by
      ext r
      simp
    rw [hset]
    exact integral_congr_ae (ae_of_all _ h)

def scoreAxis (B : κ → Option ι → ℝ) (i : ι) (r : (ι → ℝ) × ℝ) :=
  rowRead (residualRow B (some i)) (appendReal r.1 r.2)

theorem scoreAxis_joint {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {i : ι} (hi : leverage B (some i) < 1) :
    MeasurePreserving (fun r => (projectRows B r,scoreAxis B i r))
      (signInput ι 0) ((gaussianRows κ).prod standardG) := by
  exact (gaussian_residual_independent ho hi).comp (appendReal_preserving ι)

def scoreTest (B : κ → ι → ℝ) (i : ι) (z : (κ → ℝ) × ℝ) :=
  rawSignScore (rowRead (readColumn B i) z.1 + leftoverSd B i * z.2)

omit [Fintype ι] in
theorem scoreTest_meas (B : κ → ι → ℝ) (i : ι) : Measurable (scoreTest B i) := by
  have hm : Measurable (rowRead (readColumn B i)) := by
    apply Finset.measurable_sum
    intro j _
    exact (measurable_pi_apply j).const_mul _
  exact rawSignScore_meas.comp ((hm.comp measurable_fst).add
    (measurable_snd.const_mul (leftoverSd B i)))

theorem scoreTest_input {B : κ → Option ι → ℝ} {i : ι}
    (hi : leverage B (some i) < 1) (r : (ι → ℝ) × ℝ) :
    scoreTest B (some i) (projectRows B r,scoreAxis B i r) = rawSignScore (r.1 i) := by
  unfold scoreTest
  apply congrArg rawSignScore
  exact coordinate_recovery hi (appendReal r.1 r.2)

omit [Fintype ι] in
theorem scoreTest_integral {B : κ → ι → ℝ} {i : ι}
    (hi : leverage B i < 1) (z : κ → ℝ) :
    (∫ h, scoreTest B i (z,h) ∂standardG) = projectedTerm B i z :=
  rawSignScore_expectation (rowRead (readColumn B i) z) (leftoverSd_pos hi)

theorem score_projection_coordinate {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {i : ι} (hi : leverage B (some i) < 1) :
    Integrable (projectedTerm B (some i)) (gaussianRows κ) ∧
    ∀ s : Set (κ → ℝ), MeasurableSet s →
      (∫ z in s, projectedTerm B (some i) z ∂gaussianRows κ) =
        ∫ r in projectRows B ⁻¹' s, rawSignScore (r.1 i) ∂signInput ι 0 := by
  exact independent_axis_integral (T := projectRows B) (g := scoreAxis B i)
    (F := scoreTest B (some i)) (f := fun r => rawSignScore (r.1 i))
    (A := projectedTerm B (some i)) (scoreAxis_joint ho hi) (scoreTest_meas B (some i))
    (score_input_int i) (scoreTest_input hi) (scoreTest_integral hi)

theorem projectedSum_integrable {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    Integrable (projectedSum B) (gaussianRows κ) :=
  integrable_finsetSum _ fun i _ =>
    (score_projection_coordinate ho (lt_of_le_of_lt (hl i) (by norm_num))).1

theorem projectedSum_score {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    IsProjectedScore B (projectedSum B) := by
  refine ⟨Finset.measurable_sum _ (fun i _ => projectedTerm_meas B (some i)),?_⟩
  intro s hs
  have hi (i : ι) := score_projection_coordinate ho (lt_of_le_of_lt (hl i) (by norm_num))
  unfold projectedSum
  change _ = ∫ r in projectRows B ⁻¹' s, ∑ i, rawSignScore (r.1 i) ∂signInput ι 0
  rw [integral_finsetSum _ (fun i _ => (hi i).1.restrict),
    integral_finsetSum _ (fun i _ => (score_input_int i).restrict)]
  exact Finset.sum_congr rfl (fun i _ => (hi i).2 s hs)

theorem projectedScore_formula {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) {A : (κ → ℝ) → ℝ} (ha : IsProjectedScore B A)
    (hi : Integrable A (gaussianRows κ)) :
    A =ᵐ[gaussianRows κ] projectedSum B := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (projectedSum_integrable ho hl)
  intro s hs _
  exact (ha.2 s hs).trans ((projectedSum_score ho hl).2 s hs).symm

end
end V8.RealModel
