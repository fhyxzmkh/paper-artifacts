import V8Math.TravelGaussian
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section

private theorem band_measure_le_gaussian {μ ε : ℝ} {P : Measure ℝ} (hp : InBand μ ε P) :
    P ≤ ENNReal.ofReal (1+ε) • gaussianReal μ 1 := by
  obtain ⟨_,w,_,hw,rfl⟩ := hp
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hw] with x hx
  exact ENNReal.ofReal_le_ofReal hx.2

private theorem band_pair_measure_le_gaussian {μ ε : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) :
    P.prod P ≤ (ENNReal.ofReal (1+ε))^2 • (gaussianReal μ 1).prod (gaussianReal μ 1) := by
  have hm := band_measure_le_gaussian hp
  simpa only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,sq] using
    Measure.prod_mono hm hm

private theorem integral_pair_exp {P : Measure ℝ} [IsProbabilityMeasure P] (u : ℝ) :
    (∫ z : ℝ × ℝ, exp (u*(z.1-z.2)) ∂P.prod P) =
      (∫ x, exp (u*x) ∂P)*(∫ x, exp (-u*x) ∂P) := by
  have he (z : ℝ × ℝ) : exp (u*(z.1-z.2)) = exp (u*z.1)*exp ((-u)*z.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact integral_prod_mul (fun x : ℝ => exp (u*x)) (fun x : ℝ => exp ((-u)*x))

private theorem cosh_pair_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hexp : ∀ u : ℝ, Integrable (fun x => exp (u*x)) P) (u : ℝ) :
    Integrable (fun z : ℝ × ℝ => cosh (u*(z.1-z.2))-1) (P.prod P) ∧
      (∫ z : ℝ × ℝ, (cosh (u*(z.1-z.2))-1) ∂P.prod P) =
        (∫ x, exp (u*x) ∂P)*(∫ x, exp (-u*x) ∂P)-1 := by
  have hi (a : ℝ) : Integrable (fun z : ℝ × ℝ => exp (a*(z.1-z.2))) (P.prod P) := by
    simp_rw [mul_sub,sub_eq_add_neg,← neg_mul,Real.exp_add]
    exact (hexp a).mul_prod (hexp (-a))
  have he (z : ℝ × ℝ) : cosh (u*(z.1-z.2)) =
      (exp (u*(z.1-z.2))+exp ((-u)*(z.1-z.2)))/2 := by
    rw [Real.cosh_eq,neg_mul]
  simp_rw [he]
  have hh : Integrable (fun z : ℝ × ℝ => (exp (u*(z.1-z.2))+exp ((-u)*(z.1-z.2)))/2)
      (P.prod P) := ((hi u).add (hi (-u))).div_const _
  refine ⟨hh.sub (integrable_const _),?_⟩
  rw [integral_sub hh (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_div,integral_add (hi u) (hi (-u)),integral_pair_exp u,integral_pair_exp (-u),neg_neg]
  ring

private theorem gaussian_pair_cosh {μ u : ℝ} :
    (∫ z : ℝ × ℝ, (cosh (u*(z.1-z.2))-1) ∂(gaussianReal μ 1).prod (gaussianReal μ 1)) =
      exp (u^2)-1 := by
  rw [(cosh_pair_integral (fun _ => integrable_exp_mul_gaussianReal _) u).2]
  have h (a : ℝ) : (∫ x, exp (a*x) ∂gaussianReal μ 1) = exp (μ*a+a^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ:=μ) (v:=1)) a
  rw [h u,h (-u),← Real.exp_add]
  congr 2
  ring

private theorem scaled_exp_lower {c x : ℝ} (hc : 1 ≤ c) :
    1+c*(exp x-1) ≤ exp (c*x) := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (c*x))
    (show 0 ≤ 1-1/c from sub_nonneg.mpr ((div_le_one hp).mpr hc))
    (show 0 ≤ 1/c by positivity) (show 1-1/c+1/c=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at hh
  rw [show 1/c*(c*x) = x by field_simp] at hh
  have h := mul_le_mul_of_nonneg_left hh hp.le
  rwa [show c*(1-1/c+1/c*exp (c*x)) = c-1+exp (c*x) by field_simp,
    show c-1+exp (c*x) = exp (c*x)+(c-1) by ring,
    show c*exp x = 1+c*(exp x-1)+(c-1) by ring,add_le_add_iff_right] at h

/-- A selected report centered at its own mean has the MGF bound used by the search. -/
theorem InBand.report_subgaussian {μ ε : ℝ} {P : Measure ℝ} (hp : InBand μ ε P)
    (he : ε ∈ Icc (0:ℝ) (1/2)) :
    HasSubgaussianMGF (fun x => x-(∫ y, y ∂P)) (9/2 : NNReal) P := by
  let _ := hp.1
  let ν := ∫ y, y ∂P
  have he' : ε ≤ 1 := he.2.trans (by norm_num)
  have hp0 : 0 ≤ 1+ε := by linarith [he.1]
  have hexp (u : ℝ) : Integrable (fun x => exp (u*x)) P :=
    hp.integrable he' (integrable_exp_mul_gaussianReal u)
  have hId : Integrable (fun x => x) P := (hp.second he').integrable one_le_two
  have hsplit (u x : ℝ) : exp (u*(x-ν)) = exp ((-u)*ν)*exp (u*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨fun u => ?_,fun u => ?_⟩
  · change Integrable (fun x => exp (u*(x-ν))) P
    simp_rw [hsplit]
    exact (hexp u).const_mul _
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all P fun x => mem_univ ((-u)*x)) (hId.const_mul (-u)) (hexp (-u))
  rw [integral_const_mul] at hJ
  have hz := (cosh_pair_integral (fun v => integrable_exp_mul_gaussianReal (μ:=μ) (v:=1) v) u).1
  have hsub := integral_mono_measure (band_pair_measure_le_gaussian hp)
    (ae_of_all _ fun z => sub_nonneg.mpr (one_le_cosh (u*(z.1-z.2))))
    (hz.smul_measure (by finiteness))
  rw [(cosh_pair_integral hexp u).2,integral_smul_measure,smul_eq_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hp0,gaussian_pair_cosh] at hsub
  have hexpn : 0 ≤ exp (u^2)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (sq_nonneg _))
  have hwidth : (1+ε)^2 ≤ (9/4:ℝ) := by
    have hh := pow_le_pow_left₀ hp0 (show 1+ε ≤ 3/2 by linarith [he.2]) 2
    norm_num at hh
    exact hh
  change (∫ x, exp (u*(x-ν)) ∂P) ≤ _
  simp_rw [hsplit]
  rw [integral_const_mul]
  calc
    _ ≤ (∫ x, exp (u*x) ∂P)*(∫ x, exp (-u*x) ∂P) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hJ (integral_nonneg fun _ => (exp_pos _).le)
    _ ≤ 1+(1+ε)^2*(exp (u^2)-1) := by linarith only [hsub]
    _ ≤ 1+(9/4:ℝ)*(exp (u^2)-1) := add_le_add_right (mul_le_mul_of_nonneg_right hwidth hexpn) _
    _ ≤ exp ((9/4:ℝ)*u^2) := scaled_exp_lower (by norm_num)
    _ = _ := by norm_num; ring

end
end V8.RealModel

