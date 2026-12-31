import V8Math.ProxyVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {s f g : ℝ → ℝ}

theorem proxy_second (C : I → I → ℝ) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyStatistic C s f g x^2 ∂repetitions I P) =
    diagonalPrice C*(∫ x, s x^2 ∂P)+(∫ x, proxyOff C f g x^2 ∂repetitions I P) := by
  have hl := proxy_diag_lp C hs
  have hr := proxy_off_lp C hf hg
  have hi : Integrable (fun x => proxyDiagonal C s x*proxyOff C f g x) (repetitions I P) :=
    hl.integrable_mul hr
  have he (x : I → ℝ) : proxyStatistic C s f g x^2 =
      proxyDiagonal C s x^2+proxyOff C f g x^2-2*(proxyDiagonal C s x*proxyOff C f g x) := by
    rw [proxyStatistic];ring
  have hh : Integrable (fun x => proxyDiagonal C s x^2+proxyOff C f g x^2) (repetitions I P) :=
    hl.integrable_sq.add hr.integrable_sq
  simp_rw [he]
  rw [integral_sub hh (hi.const_mul _),integral_add hl.integrable_sq hr.integrable_sq,
    integral_const_mul,proxy_mixed_zero C hs hf hg,mul_zero,sub_zero,proxy_diag_second C hs]

theorem proxy_information (C : I → I → ℝ) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyStatistic C s f g x^2 ∂repetitions I P) ≤
    diagonalPrice C*(∫ x, s x^2 ∂P)+mixingPrice C*proxyVariance P f g := by
  rw [proxy_second C hs hf hg]
  exact add_le_add le_rfl (proxy_off_bound C hf hg)

variable [Fintype J] {B : J → I → ℝ}

theorem gram_information (ho : OrthoRows B) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyStatistic (gramEntry B) s f g x^2 ∂repetitions I P) ≤
      (∑ i, leverage B i ^2)*(∫ x, s x^2 ∂P) +
      (∑ i, leverage B i*(1-leverage B i))*proxyVariance P f g := by
  simpa only [(gram_prices ho).1,(gram_prices ho).2] using
    proxy_information (gramEntry B) hs hf hg

theorem proxy_sharp (ho : OrthoRows B) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) {w : ℝ} (hw : 0 < w)
    (hc : 2*proxySquare P f g ≤ w*(∫ x, s x^2 ∂P)) :
    (∫ x, proxyStatistic (proxyMatrix B w) s f g x^2 ∂repetitions I P) ≤
      (∫ x, s x^2 ∂P)*projectionPrice B w := by
  apply (proxy_information _ hs hf hg).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((proxy_variance_le hf.lp hg.lp).trans hc) (mixing_nonneg _))).trans
  rw [← proxy_total ho hw]
  exact le_of_eq (by ring)

end
end V8.RealModel
