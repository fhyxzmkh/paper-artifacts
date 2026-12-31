import V8Math.ProjectedExchange
import V8Math.ProjectedRounding
import V8Math.ProjectedProduct
import V8Math.ProxyAverage

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel
noncomputable section

private theorem projected_pair_transfer_score {I : Type} [Fintype I] [DecidableEq I]
    (p w : I → ℝ) (i j : I) (t : ℝ) :
    (∑ k, projectedPairTransfer p i j t k*w k) = (∑ k, p k*w k)+t*(w i-w j) := by
  simp_rw [projectedPairTransfer,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

private theorem projected_pair_transfer_sq {I : Type} [Fintype I] [DecidableEq I]
    (p : I → ℝ) {i j : I} (hij : i ≠ j) (t : ℝ) :
    (∑ k, (projectedPairTransfer p i j t k)^2) =
      2*t^2+2*(p i-p j)*t+∑ k, p k^2 := by
  have he (k : I) : (projectedPairTransfer p i j t k)^2 =
      p k^2+(if k=i then 2*p i*t+t^2 else 0)+(if k=j then -2*p j*t+t^2 else 0) := by
    by_cases hi : k=i
    · subst k
      simp only [projectedPairTransfer,ite_true,ite_eq_right hij,sub_zero,add_zero]
      ring
    by_cases hj : k=j
    · subst k
      simp only [projectedPairTransfer,ite_true,ite_eq_right hi,add_zero]
      ring
    · simp [projectedPairTransfer,hi,hj]
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- Convex exchange moves yield the exact diagonal deficit after rounding. -/
theorem projected_kernel_rounding {I : Type} [Fintype I] {P : Measure ℝ}
    [IsProbabilityMeasure P] {s : ℝ → ℝ} (hs : CenterTerm P s)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (y c : ℝ) (m : ℕ)
    (hCurv : ∀ p : I → ℝ, (∀ k, p k ∈ Icc (0:ℝ) 1) → (∑ k, p k) = (m:ℝ) →
      ∀ i j, i ≠ j → 4*c ≤ ∫ x, projectedCurvature θ ψ ((∑ k, p k*s (x k))+y)*
        (s (x i)-s (x j))^2 ∂repetitions I P)
    {p : I → ℝ} (hp : ∀ k, p k ∈ Icc (0:ℝ) 1) (hps : (∑ k, p k) = (m:ℝ)) :
    ∃ q : I → ℝ, (∀ k, q k = 0 ∨ q k = 1) ∧ (∑ k, q k) = (m:ℝ) ∧
      (∫ x, projectedKernel θ ψ ((∑ k, p k*s (x k))+y) ∂repetitions I P) ≤
        (∫ x, projectedKernel θ ψ ((∑ k, q k*s (x k))+y) ∂repetitions I P) -
          c*(∑ k, p k*(1-p k)) := by
  classical
  let F (p : I → ℝ) := (∫ x, projectedKernel θ ψ ((∑ k, p k*s (x k))+y) ∂repetitions I P) -
    c*(∑ k, p k^2)
  have hc (p : I → ℝ) (hp : ∀ k, p k ∈ Icc (0:ℝ) 1) (hps : (∑ k, p k) = (m:ℝ))
      (i j : I) (hij : i ≠ j) : ConvexOn ℝ (projectedPairSegment p i j)
        (fun t => F (projectedPairTransfer p i j t)) := by
    let X (x : I → ℝ) := (∑ k, p k*s (x k))+y
    let D (x : I → ℝ) := s (x i)-s (x j)
    have mX : Measurable X :=
      (Finset.measurable_sum _ fun k _ => (hs.meas.comp (measurable_pi_apply k)).const_mul _).add_const y
    have mD : Measurable D :=
      (hs.meas.comp (measurable_pi_apply i)).sub (hs.meas.comp (measurable_pi_apply j))
    have hX : MemLp X 2 (repetitions I P) :=
      (proxy_diag_lp (fun i _ => p i) hs).add (memLp_const y)
    have hD : MemLp D 2 (repetitions I P) := (proxy_lp hs.lp i).sub (proxy_lp hs.lp j)
    have hS : Convex ℝ (projectedPairSegment p i j) := convex_Icc _ _
    have hst (t : ℝ) (ht : t ∈ interior (projectedPairSegment p i j)) :
        4*c ≤ ∫ x, projectedCurvature θ ψ (X x+t*D x)*(D x)^2 ∂repetitions I P := by
      have h := hCurv (projectedPairTransfer p i j t) (projected_pair_transfer_bounds hp hij
        (interior_subset ht)) ((projected_pair_transfer_sum p i j t).trans hps) i j hij
      simp_rw [projected_pair_transfer_score] at h
      unfold X D
      simpa only [add_right_comm _ y] using h
    have hcv := projected_exchange_convex hθ hψ mX mD hX hD hS c (2*c*(p i-p j))
      (c*(∑ k, p k^2)) hst
    have he (t : ℝ) : F (projectedPairTransfer p i j t) =
        (∫ x, projectedKernel θ ψ (X x+t*D x) ∂repetitions I P) -
          (2*c*t^2+2*c*(p i-p j)*t+c*(∑ k,p k^2)) := by
      unfold F
      simp_rw [projected_pair_transfer_score,projected_pair_transfer_sq p hij]
      have hg (x : I → ℝ) : (∑ k, p k*s (x k))+t*(s (x i)-s (x j))+y = X x+t*D x := by
        unfold X D
        ring
      simp_rw [hg]
      ring
    simp_rw [he]
    exact hcv
  obtain ⟨q,hq,hqs,hF⟩ := projected_round_pair_convex F m hc hp hps
  refine ⟨q,hq,hqs,?_⟩
  have hsq : (∑ k, q k^2) = (m:ℝ) := by
    have he (k : I) : q k^2 = q k := by
      rcases hq k with h | h <;> simp [h]
    simpa only [he] using hqs
  have hdiff : (∑ k, p k*(1-p k)) = (m:ℝ)-(∑ k, p k^2) := by
    simp_rw [mul_sub,mul_one,← pow_two,Finset.sum_sub_distrib,hps]
  unfold F at hF
  rw [hsq] at hF
  rw [hdiff,mul_sub]
  linarith only [hF]

end
end V8.RealModel

