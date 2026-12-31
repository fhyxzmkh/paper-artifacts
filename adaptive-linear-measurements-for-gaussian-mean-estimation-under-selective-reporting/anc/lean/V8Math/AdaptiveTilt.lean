import V8Math.RowTranslate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {B : (I → ℝ) → Fin n → I → ℝ}

def pathWeight (B : (I → ℝ) → Fin n → I → ℝ) (d x : I → ℝ) :=
  rowWeight (pathProjection (B x) d) x

def pathLinear (B : (I → ℝ) → Fin n → I → ℝ) (d x : I → ℝ) :=
  rowRead (pathProjection (B x) d) x

theorem AdaptiveRows.average (h : AdaptiveRows B) {F G : (I → ℝ) → ℝ}
    (mF : Measurable F) (hF : Integrable F (gaussianRows I))
    (he : ∀ x, (∫ y, F (redraw (B x) x y) ∂gaussianRows I) = G x) :
    Integrable G (gaussianRows I) ∧
    (∫ x, G x ∂gaussianRows I) = ∫ x, F x ∂gaussianRows I := by
  have hp := adaptive_refresh h
  have hi := hp.integrable_comp_of_integrable hF
  have hn : (fun x => ∫ y, (F ∘ refreshPath B) (x,y) ∂gaussianRows I) = G := funext he
  exact ⟨hn ▸ hi.integral_prod_left,(congrArg (fun g => ∫ x, g x ∂gaussianRows I) hn.symm).trans
    ((integral_prod _ hi).symm.trans (preserved_integral hp mF).symm)⟩

theorem AdaptiveRows.pathWeight_one (h : AdaptiveRows B) (d : I → ℝ) :
    Integrable (pathWeight B d) (gaussianRows I) ∧
    (∫ x, pathWeight B d x ∂gaussianRows I) = 1 := by
  rw [← rowWeight_one d]
  refine h.average (rowWeight_meas d) ((rowWeight_lp d).integrable (by norm_num)) ?_
  intro x
  simp_rw [redraw_weight]
  rw [integral_const_mul,rowWeight_one,mul_one]
  rfl

theorem AdaptiveRows.pathLinear_mean (h : AdaptiveRows B) (d : I → ℝ) :
    Integrable (pathLinear B d) (gaussianRows I) ∧
    (∫ x, pathLinear B d x ∂gaussianRows I) = 0 := by
  have hi : Integrable (rowRead d) (gaussianRows I) :=
    (rowRead_lp standardG_memLp d).integrable (by norm_num)
  rw [← rowRead_zero_mean d]
  have hm : Measurable (rowRead d) := by unfold rowRead;fun_prop
  refine h.average hm hi ?_
  intro x
  have hr : Integrable (rowRead (residualMap (B x) d)) (gaussianRows I) :=
    (rowRead_lp standardG_memLp _).integrable (by norm_num)
  simp_rw [redraw_read]
  rw [integral_add (integrable_const _) hr,rowRead_zero_mean,add_zero,integral_const,
    probReal_univ,one_smul]
  rfl

theorem AdaptiveRows.pathWeight_test (h : AdaptiveRows B) (d : I → ℝ) {F : (I → ℝ) → ℝ}
    (mf : Measurable F) (hf : UniformBound F)
    (hfrozen : ∀ x y, SameAnswers (B x) x y → F y = F x) :
    (∫ x, pathWeight B d x * F x ∂gaussianRows I) = ∫ x, F (x+d) ∂gaussianRows I := by
  have hi := hf.mul_integrable mf ((rowWeight_lp d).integrable (by norm_num))
  have hm : Measurable (fun x => rowWeight d x*F x) := (rowWeight_meas d).mul mf
  have he (x : I → ℝ) : (∫ y, rowWeight d (redraw (B x) x y)*F (redraw (B x) x y)
      ∂gaussianRows I) = pathWeight B d x * F x := by
    simp_rw [redraw_weight,show ∀ y, F (redraw (B x) x y) = F x from
      fun y => hfrozen _ _ (redraw_answers _ _ y)]
    rw [integral_mul_const,integral_const_mul,rowWeight_one,mul_one]
    rfl
  rw [(h.average hm hi (G := fun x => pathWeight B d x*F x) he).2,
    (rowTranslate_law d).expect (measurable_id'.add_const _) mf]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

end
end V8.RealModel
