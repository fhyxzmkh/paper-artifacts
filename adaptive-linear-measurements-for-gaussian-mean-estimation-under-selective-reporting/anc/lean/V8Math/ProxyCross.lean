import V8Math.ProxyCancel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {f g : ℝ → ℝ} {i j k l : I}

def proxySquare (P : Measure ℝ) (f g : ℝ → ℝ) :=
  (∫ x, f x^2 ∂P)*(∫ x, g x^2 ∂P)

def proxyReverse (P : Measure ℝ) (f g : ℝ → ℝ) := (∫ x, f x*g x ∂P)^2
def proxyVariance (P : Measure ℝ) (f g : ℝ → ℝ) := proxySquare P f g+proxyReverse P f g

theorem proxy_cross_diag (P : Measure ℝ) [IsProbabilityMeasure P] (f g : ℝ → ℝ) (h : i ≠ j) :
    (∫ x, f (x i)*g (x j)*(f (x i)*g (x j)) ∂repetitions I P) = proxySquare P f g := by
  simp_rw [← sq,mul_pow]
  exact proxy_prod2 P (fun y => f y^2) (fun y => g y^2) h

theorem proxy_cross_rev (P : Measure ℝ) [IsProbabilityMeasure P] (f g : ℝ → ℝ) (h : i ≠ j) :
    (∫ x, f (x i)*g (x j)*(f (x j)*g (x i)) ∂repetitions I P) = proxyReverse P f g := by
  have he (x : I → ℝ) : f (x i)*g (x j)*(f (x j)*g (x i)) =
      f (x i)*g (x i)*(f (x j)*g (x j)) := by ring
  simp_rw [he]
  rw [proxyReverse,sq]
  exact proxy_prod2 P (fun y => f y*g y) (fun y => f y*g y) h

theorem proxy_cross (hf : (∫ u, f u ∂P) = 0) (hg : (∫ u, g u ∂P) = 0)
    (h : i ≠ j) (h' : k ≠ l) :
    (∫ x, f (x i)*g (x j)*(f (x k)*g (x l)) ∂repetitions I P) =
      (if i = k ∧ j = l then proxySquare P f g else 0)+
      (if i = l ∧ j = k then proxyReverse P f g else 0) := by
  by_cases hd : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := hd
    simp [h,proxy_cross_diag P f g h]
  by_cases hr : i = l ∧ j = k
  · obtain ⟨rfl,rfl⟩ := hr
    simp [h,proxy_cross_rev P f g h]
  rw [ite_eq_right hd,ite_eq_right hr,zero_add]
  by_cases hi : i ≠ k ∧ i ≠ l
  · exact proxy_four hf g f g h hi.1 hi.2
  have hj : j ≠ k ∧ j ≠ l := by grind
  simp_rw [show ∀ x : I → ℝ, f (x i)*g (x j) = g (x j)*f (x i) from fun _ => mul_comm _ _]
  exact proxy_four hg f f g h.symm hj.1 hj.2


end
end V8.RealModel
