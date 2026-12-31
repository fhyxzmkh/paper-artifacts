import V8Math.SwitchPowers

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem switchT_residual (v : ℝ) :
    (∫ p, (capH v p.1+capScore 2 p.2 - switchT v p)*switchT v p ∂planeG) = 0 := by
  by_cases hv : |v| ≤ 1/2
  · have he (p : ℝ × ℝ) : (capH v p.1+capScore 2 p.2 - switchT v p)*switchT v p =
        (capH v p.1-capScore 4 v)*(capScore 4 v+capScore 2 p.2) := by
      rw [switchT,ite_eq_left hv]
      ring
    simp_rw [he]
    rw [integral_prod_mul (fun x => capH v x-capScore 4 v)
      (fun y => capScore 4 v+capScore 2 y),
      integral_sub (capH_four_lp v).integrable (integrable_const _),
      capH_mean,integral_const,probReal_univ,one_smul,sub_self,zero_mul]
  · have he (p : ℝ × ℝ) : (capH v p.1+capScore 2 p.2 - switchT v p)*switchT v p =
        capH v p.1*capScore 2 p.2 := by
      rw [switchT,ite_eq_right hv]
      ring
    simp_rw [he]
    rw [integral_prod_mul (capH v) (capScore 2),capScore_mean,mul_zero]

theorem switchT_spare (v : ℝ) :
    (∫ p, p.2*switchT v p ∂planeG) = 0 := by
  by_cases hv : |v| ≤ 1/2
  · have he (p : ℝ × ℝ) : p.2*switchT v p =
        capScore 4 v * p.2 + p.2*capScore 2 p.2 := by
      rw [switchT,ite_eq_left hv]
      ring
    have hi : Integrable (fun x => x*capScore 2 x) standardG :=
      standardG_memLp.integrable_mul (capScore_fourLp 2).second
    simp_rw [he]
    rw [integral_fun_snd (fun x => capScore 4 v*x+x*capScore 2 x),
      integral_add (std_fourLp.integrable.const_mul _) hi,integral_const_mul,
      integral_id_gaussianReal,capScore_two_centered,mul_zero,add_zero,smul_zero]
  · have he (p : ℝ × ℝ) : p.2*switchT v p = capH v p.1*p.2 := by
      rw [switchT,ite_eq_right hv,mul_comm]
    simp_rw [he]
    rw [integral_prod_mul (capH v) (fun x : ℝ => x),integral_id_gaussianReal,mul_zero]

end
end V8.RealModel
