import V8Math.ProxyIndep

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {f g : ℝ → ℝ} {i j k l : I}

theorem proxy_cancel {a : I → ℝ → ℝ} (h : (∫ u, a i u ∂P) = 0) :
    (∫ x, ∏ r, a r (x r) ∂repetitions I P) = 0 := by
  rw [repetitions,integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

theorem proxy_three (hf : (∫ u, f u ∂P) = 0) (g v : ℝ → ℝ)
    (h₁ : i ≠ j) (h₂ : i ≠ k) :
    (∫ x, f (x i)*g (x j)*v (x k) ∂repetitions I P) = 0 := by
  have h := proxy_cancel (i := i) (P := P)
    (a := fun r u => proxyLeaf i f r u * proxyLeaf j g r u * proxyLeaf k v r u) (by
      simp [proxyLeaf,h₁,h₂,hf])
  simpa only [Finset.prod_mul_distrib,proxy_prod] using h

theorem proxy_four (hf : (∫ u, f u ∂P) = 0) (g v w : ℝ → ℝ)
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : i ≠ l) :
    (∫ x, f (x i)*g (x j)*(v (x k)*w (x l)) ∂repetitions I P) = 0 := by
  have h := proxy_cancel (i := i) (P := P) (a := fun r u =>
    proxyLeaf i f r u * proxyLeaf j g r u * (proxyLeaf k v r u * proxyLeaf l w r u)) (by
      simp [proxyLeaf,h₁,h₂,h₃,hf])
  simpa only [Finset.prod_mul_distrib,proxy_prod] using h

theorem proxy_response (hf : (∫ u, f u ∂P) = 0) (hg : (∫ u, g u ∂P) = 0) (s : ℝ → ℝ)
    (h : i ≠ j) (k : I) :
    (∫ x, s (x k)*(f (x i)*g (x j)) ∂repetitions I P) = 0 := by
  by_cases hk : i = k
  · subst k
    simp_rw [mul_comm (s _),mul_comm (f _)]
    exact proxy_three hg f s h.symm h.symm
  simp_rw [mul_comm (s _)]
  exact proxy_three hf g s h hk

end
end V8.RealModel
