import Paper.NormalDensityTransfer
import Paper.NormalMinimaxBounded
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Paper MeasureTheory ProbabilityTheory
namespace Sprint

lemma affinity_point (b z r : ℝ) :
    (4*Real.exp (-(b^2)/2))*standardNormalDensity z ≤
    standardNormalDensity (z-b) * (r-1)^2 + standardNormalDensity (z-(-b)) * (r-(-1))^2 +
    (standardNormalDensity (z-b) + standardNormalDensity (z-(-b))) := by
  let u := Real.exp (-((z-b)^2)/4)
  let v := Real.exp (-((z-(-b))^2)/4)
  have hu : Real.exp (-((z-b)^2)/2) = u^2 := by
    unfold u; rw [sq (Real.exp _),← Real.exp_add]; congr 1;ring
  have hv : Real.exp (-((z-(-b))^2)/2) = v^2 := by
    unfold v; rw [sq (Real.exp _),← Real.exp_add]; congr 1;ring
  have huv : Real.exp (-(b^2)/2) * Real.exp (-(z^2)/2) = u*v := by
    unfold u v; rw [← Real.exp_add,← Real.exp_add];congr 1;ring
  unfold standardNormalDensity
  rw [hu,hv]
  field_simp
  simp only [neg_div] at huv
  nlinarith only [huv,sq_nonneg (u*(1-r)-v),sq_nonneg (v*(1+r)-u)]

lemma density_loss_int (d : NormalBoundedRule) (θ : NormalParameter) (m : ℝ) :
    Integrable (fun z => standardNormalDensity (z-m) * (d.val z - θ.val)^2) := by
  refine ((integrable_standardNormalDensity_translate m).mul_const (4:ℝ)).mono' ?_ ?_
  · exact (((continuous_standardNormalDensity.comp (continuous_id.sub continuous_const)).measurable).mul
      ((d.property.1.sub_const _).pow_const _)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    have h : 0 ≤ standardNormalDensity (z-m) := by unfold standardNormalDensity;positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (normalBoundedLoss_le_four (d.property.2 z) θ) h

theorem normal_lower (b : ℝ) : 1-b^2 ≤ normalMinimax b := by
  by_contra! h
  let η := (1-b^2-normalMinimax b)/2
  have he : 0 < η := by unfold η;linarith
  obtain ⟨d,hd,hD,hr⟩ := exists_boundedRule_normalMinimax_risk_le_add b η he
  let dp : NormalBoundedRule := ⟨d,hd,hD⟩
  let t : NormalParameter := ⟨1,by constructor <;> norm_num⟩
  let s : NormalParameter := ⟨-1,by constructor <;> norm_num⟩
  have hp := hr t
  have hm := hr s
  change (∫ z, (d z - 1)^2 ∂gaussianReal (b * 1) 1) ≤ _ at hp
  change (∫ z, (d z - (-1))^2 ∂gaussianReal (b * (-1)) 1) ≤ _ at hm
  rw [mul_one,gaussianReal_unit_integral_density] at hp
  rw [mul_neg_one,gaussianReal_unit_integral_density] at hm
  have ep : Integrable (fun z => standardNormalDensity (z-b) * (d z - 1)^2) :=
    density_loss_int dp t b
  have em : Integrable (fun z => standardNormalDensity (z-(-b)) * (d z - (-1))^2) :=
    density_loss_int dp s (-b)
  have wp := integrable_standardNormalDensity_translate b
  have wm := integrable_standardNormalDensity_translate (-b)
  have bound := integral_mono
    (integrable_standardNormalDensity.const_mul (4*Real.exp (-(b^2)/2)))
    ((ep.add em).add (wp.add wm)) (fun z => affinity_point b z (d z))
  have add := integral_add (ep.add em) (wp.add wm)
  simp only [Pi.add_apply] at add bound
  rw [integral_add ep em,integral_add wp wm,integral_sub_right_eq_self standardNormalDensity b,
    integral_sub_right_eq_self standardNormalDensity (-b),integral_standardNormalDensity] at add
  rw [add,integral_const_mul,integral_standardNormalDensity] at bound
  unfold η at hp hm
  linarith only [hp,hm,bound,h,Real.add_one_le_exp (-(b^2)/2)]

#print axioms normal_lower
end Sprint
