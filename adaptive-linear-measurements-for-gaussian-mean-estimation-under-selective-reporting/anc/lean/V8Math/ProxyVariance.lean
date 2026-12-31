import V8Math.ProxyAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {s f g : ℝ → ℝ}

def reversePrice (C : I → I → ℝ) := ∑ j, ∑ i ∈ Finset.univ.erase j, C i j*C j i

theorem off_comm (u : I → I → ℝ) :
    (∑ j, ∑ i ∈ Finset.univ.erase j, u i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, u i j := by
  have h (j : I) : (∑ i ∈ Finset.univ.erase j, u i j) = (∑ i, u i j)-u j j :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ (fun i => u i j) (Finset.mem_univ j))
  have k (i : I) : (∑ j ∈ Finset.univ.erase i, u i j) = (∑ j, u i j)-u i i :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ (fun j => u i j) (Finset.mem_univ i))
  simp_rw [h,k,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem reverse_le_mixing (C : I → I → ℝ) : reversePrice C ≤ mixingPrice C := by
  have he : 2*mixingPrice C = ∑ j, ∑ i ∈ Finset.univ.erase j, (C i j^2+C j i^2) := by
    simp only [Finset.sum_add_distrib]
    rw [two_mul,mixingPrice,off_comm (fun i j => C i j^2)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [he,reversePrice]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (C i j-C j i)]

theorem proxy_off_second (C : I → I → ℝ) (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyOff C f g x^2 ∂repetitions I P) =
      mixingPrice C*proxySquare P f g+reversePrice C*proxyReverse P f g := by
  simp_rw [sq (proxyOff C f g _)]
  rw [proxy_off_test C hf hg (proxy_off_lp C hf hg),mixingPrice,reversePrice]
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  simp_rw [mul_comm (proxyOff C f g _),proxy_average C hf hg (Finset.mem_erase.mp hi).1]
  ring

theorem proxy_off_bound (C : I → I → ℝ) (hf : CenterTerm P f) (hg : CenterTerm P g) :
    (∫ x, proxyOff C f g x^2 ∂repetitions I P) ≤ mixingPrice C*proxyVariance P f g := by
  rw [proxy_off_second C hf hg,proxyVariance,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (reverse_le_mixing C) (sq_nonneg _))

end
end V8.RealModel
