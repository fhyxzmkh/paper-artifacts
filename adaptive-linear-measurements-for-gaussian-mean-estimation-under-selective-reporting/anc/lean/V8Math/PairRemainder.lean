import V8Math.SlideBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def slideBudget (a t : ℝ) := 1.047*pairGramPoly a (1-t)+1/10^12

theorem slideBudget_int (a : ℝ) : Integrable (slideBudget a) unitSegment := by
  have hc : Continuous (slideBudget a) := by unfold slideBudget pairGramPoly;fun_prop
  exact hc.integrableOn_Icc

theorem slideBudget_mean (a : ℝ) :
    (∫ t, slideBudget a t ∂unitSegment) = 1.047*pairJGram a + 1/10^12 := by
  have hc : Continuous (fun t => pairGramPoly a (1-t)) := by unfold pairGramPoly;fun_prop
  have hi : Integrable (fun t => pairGramPoly a (1-t)) unitSegment := hc.integrableOn_Icc
  have he := pairJGram_eq a
  simp_rw [pairGramPoly_eq] at he
  unfold slideBudget
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,segment_integral,intervalIntegral.integral_comp_sub_left
      (pairGramPoly a),sub_self,sub_zero,he]

variable {a ε : ℝ}

theorem slideJoint_lp (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    MemLp (Function.uncurry (slideTerm a ε)) 2 (unitSegment.prod standardG) := by
  let F := fun p : ℝ × ℝ => slideTerm a ε p.1 p.2 ^ 2
  have mf : Measurable F := (slideTerm_meas a ε).pow_const (2:ℕ)
  refine (memLp_two_iff_integrable_sq (slideTerm_meas a ε).aestronglyMeasurable).mpr ?_
  change Integrable F _
  apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun t => (slideTerm_lp a ε t).integrable_sq,?_⟩
  apply (slideBudget_int a).mono' (mf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [segment_mem] with t ht
  have hv (x : ℝ) : 0 ≤ F (t,x) := sq_nonneg _
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
  simp_rw [Real.norm_of_nonneg (hv _)]
  exact slideTerm_energy ha he ht

theorem slideJoint_bound (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    (∫ p, slideTerm a ε p.1 p.2 ^ 2 ∂unitSegment.prod standardG) ≤
      1.047*pairJGram a + 1/10^12 := by
  have hi : Integrable (fun p : ℝ × ℝ => slideTerm a ε p.1 p.2 ^ 2)
      (unitSegment.prod standardG) := (slideJoint_lp ha he).integrable_sq
  rw [integral_prod _ hi,← slideBudget_mean]
  exact integral_mono_ae hi.integral_prod_left (slideBudget_int a)
    (segment_mem.mono fun _ ht => slideTerm_energy ha he ht)

theorem pairE_control (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    MemLp (pairE a ε) 2 standardG ∧
    (∫ x, pairE a ε x^2 ∂standardG) ≤ 1.047*pairJGram a + 1/10^12 := by
  have hi : Integrable (fun p : ℝ × ℝ => slideTerm a ε p.1 p.2 ^ 2)
      (unitSegment.prod standardG) := (slideJoint_lp ha he).integrable_sq
  have hh : ∀ᵐ x ∂standardG,
      pairE a ε x^2 ≤ ∫ t, slideTerm a ε t x^2 ∂unitSegment := by
    filter_upwards [hi.prod_left_ae] with x hx
    have hm : MemLp (fun t => slideTerm a ε t x) 2 unitSegment :=
      (memLp_two_iff_integrable_sq (slideTerm_integrable a ε x).aestronglyMeasurable).mpr hx
    have hh := integral_nonneg (μ := unitSegment)
      (f := fun t => (slideTerm a ε t x-pairE a ε x)^2) (fun _ => sq_nonneg _)
    rw [mean_sq_center hm] at hh
    unfold pairE at hh ⊢
    linarith only [hh]
  have hj : Integrable (fun x => pairE a ε x ^ 2) standardG := by
    apply hi.integral_prod_right.mono' ((pairE_meas a ε).pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq (pairE_meas a ε).aestronglyMeasurable).mpr hj,?_⟩
  apply (integral_mono_ae hj hi.integral_prod_right hh).trans
  rw [← integral_prod_symm _ hi]
  exact slideJoint_bound ha he

theorem tiltTranslate_mean (y : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ x, tiltTranslate y f x ∂standardG) = ∫ x, f x ∂standardG := by
  unfold tiltTranslate
  rw [shiftLikelihood_integral y (f := fun x => f (x-y)) (mf.comp (measurable_id'.sub_const y))]
  simp

theorem pairE_mean (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    (∫ x, pairE a ε x ∂standardG) = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => slideTerm a ε p.1 p.2)
      (unitSegment.prod standardG) := (slideJoint_lp ha he).integrable (by norm_num)
  have hz (t : ℝ) : (∫ x, slideTerm a ε t x ∂standardG) = 0 := by
    simp_rw [slideTerm_eq]
    rw [tiltTranslate_mean _ (moments_pairG _ _).meas,pairG_mean]
  unfold pairE
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  simp_rw [hz,integral_zero]

end
end V8.RealModel
