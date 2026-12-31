import V8Math.SignVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def capH (v x : ℝ) := capScore 2 ((v+x)/√2) + capScore 2 ((v-x)/√2)
def capW (v : ℝ) := ∫ x, (capH v x-capScore 4 v)^2 ∂standardG
def windowIntegrand (v t : ℝ) :=
  (Real.exp (-v^2/(3*(1+t)))-Real.exp (-v^2/(3*(1-t))))/√(1-t^2)

theorem capH_formula (v x : ℝ) :
    capH v x = 2*capBiasUnit*v - 2*mirroredSign (v/√3) (sumCorr 3) x := by
  have hp : 0 < √(3:ℝ) := by positivity
  have hq : 0 < √(2:ℝ) := by positivity
  have hs : corrSd (sumCorr 3) = √2/√3 := by
    rw [sumCorr_sd (by norm_num)]
    norm_num
  have ht : corrSd (-sumCorr 3) = √2/√3 := by
    rw [corrSd,neg_sq];exact hs
  have ha : corrArg (v/√3) (sumCorr 3) x = (v+x)/√2 := by
    rw [corrArg,hs,sumCorr]
    field_simp
  have hb : corrArg (v/√3) (-sumCorr 3) x = (v-x)/√2 := by
    rw [corrArg,ht,sumCorr]
    field_simp
    ring
  have hc : 2*halfUnit = capBiasUnit*√2 := by
    have hu : √(2:ℝ) = 2*halfNoise := by
      have hh := halfNoise_pos
      apply le_antisymm <;> apply le_of_sq_le_sq <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),halfNoise_square]
    rw [halfUnit,hu]
    ring
  rw [capH,capScore_two,capScore_two,mirroredSign,smoothSign,smoothSign,ha,hb]
  field_simp
  linear_combination v*hc

theorem capH_mean (v : ℝ) : (∫ x, capH v x ∂standardG) = capScore 4 v := by
  have hi := (mirroredSign_lp (v/√3) (sumCorr 3)).integrable (by norm_num)
  simp_rw [capH_formula]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,
    mirroredSign_mean _ (sumCorr_small (by norm_num)),
    capScore_four]
  ring

theorem capH_lp (v : ℝ) : MemLp (capH v) 2 standardG := by
  rw [show capH v = fun x => 2*capBiasUnit*v - 2*mirroredSign (v/√3) (sumCorr 3) x
    from funext (capH_formula v)]
  exact (memLp_const _).sub ((mirroredSign_lp _ _).const_mul _)

theorem capW_nonneg (v : ℝ) : 0 ≤ capW v := integral_nonneg fun _ => sq_nonneg _

theorem windowIntegrand_eq (v t : ℝ) :
    windowIntegrand v t = corrDensity (v/√3) 1 t - corrDensity (v/√3) (-1) t := by
  simp only [windowIntegrand,corrDensity,corrSd,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    one_mul,neg_one_mul,← sub_eq_add_neg,← neg_div,show ∀ a b c : ℝ, a/b/c = a/(b*c) from fun a b c => by ring,sub_div]

theorem capW_formula (v : ℝ) :
    capW v = (16/π) * ∫ t in (0:ℝ)..1/3, windowIntegrand v t := by
  have he (x : ℝ) : (capH v x-capScore 4 v)^2 =
      4*(mirroredSign (v/√3) (sumCorr 3) x-2*oddGaussianTail (v/√3))^2 := by
    rw [capH_formula,capScore_four]
    ring
  unfold capW
  simp_rw [he,windowIntegrand_eq]
  rw [integral_const_mul,mirroredSign_var _ (sumCorr_small (by norm_num)),sumCorr_sq (by norm_num)]
  ring

theorem capH_second (v : ℝ) :
    (∫ x, capH v x ^ 2 ∂standardG) = capScore 4 v ^ 2 + capW v := by
  rw [capW,mean_sq_center (capH_lp v),capH_mean]
  ring

end
end V8.RealModel
