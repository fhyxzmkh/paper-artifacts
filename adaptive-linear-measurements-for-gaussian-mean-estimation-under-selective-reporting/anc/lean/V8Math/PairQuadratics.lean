import V8Math.PairGram

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gram_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) (a b c : ℝ) :
    (∫ x, (a*f x+b*g x+c*h x)^2 ∂P) =
      a^2*(∫ x, f x^2 ∂P)+b^2*(∫ x, g x^2 ∂P)+c^2*(∫ x, h x^2 ∂P) +
      2*a*b*(∫ x, f x*g x ∂P)+2*a*c*(∫ x, f x*h x ∂P)+2*b*c*(∫ x, g x*h x ∂P) := by
  have hi : MemLp (fun x => a*f x+b*g x) 2 P := (hf.const_mul _).add (hg.const_mul _)
  have hj : Integrable (fun x => f x*h x) P := hf.integrable_mul hh
  have hk : Integrable (fun x => g x*h x) P := hg.integrable_mul hh
  have he (x : Ω) : (a*f x+b*g x)*(c*h x) = a*c*(f x*h x)+b*c*(g x*h x) := by ring
  rw [mean_sq_sum hi (hh.const_mul _),mean_sq_sum (hf.const_mul _) (hg.const_mul _)]
  simp_rw [he,mul_pow,show ∀ x, a*f x*(b*g x) = a*b*(f x*g x) from fun x => by ring]
  rw [integral_add (hj.const_mul _) (hk.const_mul _)]
  simp only [integral_const_mul]
  ring

theorem pairX_eq (a : ℝ) : (∫ x, pairA a x^2 ∂standardG) = pairX a := by
  have he (x : ℝ) : pairA a x^2 = pairP x^2 + a^2*x^2 - 2*a*(x*pairP x) := by
    unfold pairA
    ring
  have hi := (moments_pairP.pow 2).add ((GaussianMoments.id.pow 2).scale (a^2))
  have hj := GaussianMoments.id.mul moments_pairP
  simp_rw [he]
  rw [integral_sub hi.int (hj.int.const_mul _),integral_add (moments_pairP.int_pow _)
    (standardG_memLp.integrable_sq.const_mul _),integral_const_mul,integral_const_mul,
    pairP_second,pairP_first,standardG_second,pairX,pairScoreVariance,pairC]
  linear_combination -4*halfUnit_sq

theorem pairY_eq (a : ℝ) : (∫ x, pairB a x^2 ∂standardG) = pairY a := by
  have he := gram_three moments_pairQ.lp profileDP.moments.lp moments_quad.lp 1 a (a^2/2)
  simp only [one_mul,pairQ_second,pairDP_second,quadHermite_second,pairQ_DP,pairQ_quad,
    pairDP_quad] at he
  unfold pairB pairY
  rw [he]
  ring

def pairGramPoly (a v : ℝ) :=
  a^2*(1/3+pairStar) + (-4*a^3*(pairM₀+pairM₂))*v^1 +
  (a^4*(8/3+13*pairStar/3+3*pairM₁))*v^2 + (-6*pairC*a^5)*v^3 + (3/2*a^6)*v^4

theorem pairGramPoly_eq (a v : ℝ) :
    (∫ x, pairG a v x^2 ∂standardG) = pairGramPoly a v := by
  have h1 : MemLp pairDQ 2 standardG := profileQ.gaussD_moments.lp
  have h2 : MemLp pairD2P 2 standardG := profileDP.gaussD_moments.lp
  have h3 : MemLp pairD3 2 standardG := profileQuad.gaussD_moments.lp
  unfold pairG pairGramPoly
  rw [gram_three h1 h2 h3,pairDQ_second,pairD2P_second,pairD3_second,pairDQ_D2P,pairDQ_D3,pairD2P_D3]
  ring

theorem pairJGram_eq (a : ℝ) :
    (∫ v in (0:ℝ)..1, ∫ x, pairG a v x^2 ∂standardG) = pairJGram a := by
  simp_rw [pairGramPoly_eq,pairGramPoly]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,
      intervalIntegral.integral_const]
  unfold pairJGram
  norm_num
  ring

end
end V8.RealModel
