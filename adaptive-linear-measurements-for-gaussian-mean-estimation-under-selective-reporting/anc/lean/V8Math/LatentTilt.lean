import V8Math.AdaptiveTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {T I : Type} [MeasurableSpace T] [Fintype I] {n : ℕ}
    {P : Measure T} [IsProbabilityMeasure P]
    {B : T × (I → ℝ) → Fin n → I → ℝ} {D : T → I → ℝ}

def effectiveShift (B : T × (I → ℝ) → Fin n → I → ℝ) (D : T → I → ℝ)
    (p : T × (I → ℝ)) := pathProjection (B p) (D p.1)

def pathLog (B : T × (I → ℝ) → Fin n → I → ℝ) (D : T → I → ℝ)
    (p : T × (I → ℝ)) :=
  rowRead (effectiveShift B D p) p.2 - vectorEnergy (effectiveShift B D p)/2

theorem effectiveShift_meas (mb : Measurable B) (md : Measurable D) :
    Measurable (effectiveShift B D) :=
  pathProjection_meas.comp (mb.prodMk (md.comp measurable_fst))

omit [IsProbabilityMeasure P] in
theorem effectiveEnergy_int (mb : Measurable B) (md : Measurable D)
    (hi : Integrable (fun t => vectorEnergy (D t)) P) :
    Integrable (fun p => vectorEnergy (effectiveShift B D p)) (P.prod (gaussianRows I)) := by
  apply (hi.comp_fst (gaussianRows I)).mono' (vectorEnergy_meas.comp
    (effectiveShift_meas mb md)).aestronglyMeasurable
  exact ae_of_all _ fun p => (Real.norm_of_nonneg (vectorEnergy_nonneg _)).trans_le
    (pathProjection_contract (B p) (D p.1))

theorem effectiveRead_meas (mb : Measurable B) (md : Measurable D) :
    Measurable (fun p => rowRead (effectiveShift B D p) p.2) := by
  have h := effectiveShift_meas mb md
  unfold rowRead
  fun_prop

omit [MeasurableSpace T] in
theorem pathLog_exp (B : T × (I → ℝ) → Fin n → I → ℝ) (D : T → I → ℝ)
    (t : T) (x : I → ℝ) :
    exp (pathLog B D (t,x)) = pathWeight (fun y => B (t,y)) (D t) x := by
  rw [pathLog,vectorEnergy_eq]
  rfl

theorem pathLog_one (mb : Measurable B) (md : Measurable D)
    (hb : ∀ t, AdaptiveRows (fun x => B (t,x))) (P : Measure T) [IsProbabilityMeasure P] :
    Integrable (fun p => exp (pathLog B D p)) (P.prod (gaussianRows I)) ∧
    (∫ p, exp (pathLog B D p) ∂P.prod (gaussianRows I)) = 1 := by
  have hm : Measurable (pathLog B D) :=
    (effectiveRead_meas mb md).sub ((vectorEnergy_meas.comp (effectiveShift_meas mb md)).div_const _)
  have hn (t : T) : (∫ x, exp (pathLog B D (t,x)) ∂gaussianRows I) = 1 := by
    simp_rw [pathLog_exp]
    exact ((hb t).pathWeight_one (D t)).2
  have he : Integrable (fun p => exp (pathLog B D p)) (P.prod (gaussianRows I)) := by
    apply (integrable_prod_iff hm.exp.aestronglyMeasurable).mpr
    constructor
    · refine ae_of_all _ fun t => ?_
      simp_rw [pathLog_exp]
      exact ((hb t).pathWeight_one (D t)).1
    · simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le,hn]
      exact integrable_const _
  exact ⟨he,(integral_prod _ he).trans (integral_eq_const (ae_of_all _ hn))⟩

theorem pathLog_mean (mb : Measurable B) (md : Measurable D)
    (hb : ∀ t, AdaptiveRows (fun x => B (t,x))) (hi : Integrable (fun t => vectorEnergy (D t)) P) :
    Integrable (pathLog B D) (P.prod (gaussianRows I)) ∧
    -(∫ p, pathLog B D p ∂P.prod (gaussianRows I)) =
      (∫ p, vectorEnergy (effectiveShift B D p) ∂P.prod (gaussianRows I))/2 := by
  have he := effectiveEnergy_int mb md hi
  have hr : Integrable (fun p => rowRead (effectiveShift B D p) p.2)
      (P.prod (gaussianRows I)) := by
    apply ((he.add ((vectorEnergy_int I).comp_snd P)).div_const 2).mono'
      (effectiveRead_meas mb md).aestronglyMeasurable
    exact ae_of_all _ fun p => rowRead_budget _ _
  refine ⟨hr.sub (he.div_const _),?_⟩
  unfold pathLog
  rw [integral_sub hr (he.div_const 2),integral_prod _ hr,integral_div]
  have hn (t : T) : (∫ x, rowRead (effectiveShift B D (t,x)) x ∂gaussianRows I) = 0 :=
    ((hb t).pathLinear_mean (D t)).2
  simp only [hn,integral_zero,zero_sub,neg_neg]

end
end V8.RealModel
