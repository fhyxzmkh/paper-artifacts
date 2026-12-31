import V8Math.BinomialTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {j k : ℕ}

theorem reflected_falling (hj : 0 < j) (hjk : j ≤ k) :
    (k.descFactorial j:ℝ) ≤ ((k:ℝ)-((j:ℝ)-1)/2)^j := by
  let f := fun i : ℕ => ((k-i:ℕ):ℝ)
  let m := (k:ℝ)-((j:ℝ)-1)/2
  have h0 : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have hm : 0 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hf : (k.descFactorial j:ℝ) = ∏ i ∈ Finset.range j, f i := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  have h (i : ℕ) (hi : i ∈ Finset.range j) : f i * f (j-1-i) ≤ m^2 := by
    have hlt := Finset.mem_range.mp hi
    have ha : f i + f (j-1-i) = 2*m := by
      unfold f m
      rw [Nat.cast_sub (by omega : i ≤ k),Nat.cast_sub (by omega : j-1-i ≤ k),
        Nat.cast_sub (by omega : i ≤ j-1),Nat.cast_sub hj,Nat.cast_one]
      ring
    have hs := sq_nonneg (f i - f (j-1-i))
    have he := congrArg (fun t : ℝ => t^2) ha
    nlinarith only [hs,he]
  have hsq : (k.descFactorial j:ℝ)^2 ≤ (m^j)^2 := by
    rw [hf,sq]
    nth_rw 2 [← Finset.prod_range_reflect f j]
    have he : (m^j)^2 = ∏ _i ∈ Finset.range j, m^2 := by
      rw [Finset.prod_const,Finset.card_range,← pow_mul,← pow_mul,Nat.mul_comm j]
    rw [← Finset.prod_mul_distrib,he]
    exact Finset.prod_le_prod₀ (fun i _ => by unfold f; positivity) h
  exact le_of_sq_le_sq hsq (pow_nonneg hm _)

theorem falling_linear (hj : 3 ≤ j) (hjk : j ≤ k) :
    (k.descFactorial j:ℝ) ≤ ((k:ℝ)*(1-((j:ℝ)/k)/3))^j := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
  refine (reflected_falling (by omega) hjk).trans (pow_le_pow_left₀ (by linarith) ?_ _)
  rw [show (k:ℝ)*(1-((j:ℝ)/k)/3) = (k:ℝ)-(j:ℝ)/3 by field_simp]
  linarith

theorem shrink_root {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (1-x/3)*√(0.02+0.98*x) ≤ 0.67 := by
  obtain ⟨hl,hu⟩ := hx
  have hg : √(0.02+0.98*x) ≤ 0.51+0.49*x := by
    nlinarith [sq_nonneg (√(0.02+0.98*x)-1),Real.sq_sqrt (by positivity : 0 ≤ 0.02+0.98*x)]
  refine (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1-x/3)).trans ?_
  nlinarith [sq_nonneg (49*x-48)]

end
end V8.RealModel
