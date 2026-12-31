import V8Math.ProxyTerms

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {s f g : ℝ → ℝ} {i j : I}

theorem proxy_pick (C : I → I → ℝ) (h : i ≠ j) (a : ℝ) :
    (∑ l, ∑ k ∈ Finset.univ.erase l, C k l*(if i = k ∧ j = l then a else 0)) = C i j*a := by
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  simp

theorem proxy_average (C : I → I → ℝ) (hf : CenterTerm P f) (hg : CenterTerm P g)
    (h : i ≠ j) :
    (∫ x, f (x i)*g (x j)*proxyOff C f g x ∂repetitions I P) =
      C i j*proxySquare P f g+C j i*proxyReverse P f g := by
  have hl := proxy_prod_lp hf.lp hg.lp hf.meas hg.meas h
  rw [proxy_off_test C hf hg hl,← proxy_pick C h,← proxy_pick C h.symm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [proxy_cross hf.zero hg.zero h (Finset.mem_erase.mp hk).1,mul_add]
  simp only [and_comm]

theorem proxy_mixed_zero (C : I → I → ℝ) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyDiagonal C s x*proxyOff C f g x ∂repetitions I P) = 0 := by
  simp_rw [mul_comm (proxyDiagonal C s _)]
  rw [proxy_diag_test C hs (proxy_off_lp C hf hg)]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp_rw [mul_comm (proxyOff C f g _)]
  rw [proxy_off_test C hf hg (proxy_lp hs.lp k)]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hi => ?_
  rw [proxy_response hf.zero hg.zero _ (Finset.mem_erase.mp hi).1,mul_zero]

theorem proxy_diag_average (C : I → I → ℝ) (hs : CenterTerm P s) (i : I) :
    (∫ x, s (x i)*proxyDiagonal C s x ∂repetitions I P) =
      C i i*(∫ x, s x^2 ∂P) := by
  rw [proxy_diag_test C hs (proxy_lp hs.lp i),Finset.sum_eq_single i]
  · simp_rw [← sq]
    rw [proxy_eval P (hs.meas.pow_const 2)]
  · intro k _ hk
    rw [proxy_prod2 P _ _ (Ne.symm hk),hs.zero,zero_mul,mul_zero]
  simp

theorem proxy_diag_second (C : I → I → ℝ) (hs : CenterTerm P s) :
    (∫ x, proxyDiagonal C s x^2 ∂repetitions I P) =
    diagonalPrice C*(∫ x, s x^2 ∂P) := by
  simp_rw [sq (proxyDiagonal C s _)]
  rw [proxy_diag_test C hs (proxy_diag_lp C hs),diagonalPrice,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (proxyDiagonal C s _),proxy_diag_average C hs i]
  ring

end
end V8.RealModel
