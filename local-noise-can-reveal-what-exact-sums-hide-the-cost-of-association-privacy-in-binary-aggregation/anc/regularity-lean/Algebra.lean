import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/- Two algebraic steps in Section 5. These are NOT proofs of the asymptotic
   comparison, the probability estimates or the two main theorems. -/
set_option autoImplicit false
namespace Sprint

/-- Recover the missing empirical mean using the balanced contrast.
The inputs are the branch-averaged one-row score formulas. -/
theorem correctBias {I : Type} [Fintype I] [DecidableEq I] (x tau : I → ℝ)
    (htau : ∑ k, tau k = 0) (hunit : ∀ k, (tau k)^2 = 1)
    (j : I) (b d : ℝ) (hd : d ≠ 0) (hT : (Fintype.card I : ℝ) ≠ 0) :
    let T := (Fintype.card I : ℝ)
    let avg := (∑ k, x k) / T
    (∑ k, (b / T * x k) * ((if k = j then (1 : ℝ) else 0) - 1 / T))
      + (b / d) / T * (∑ k, ((1 + d * tau k * avg) / T) * tau k)
      = b / T * x j := by
  classical
  dsimp only
  have split (k : I) (v : ℝ) :
      ((1 + d * tau k * v) / (Fintype.card I : ℝ)) * tau k =
        (tau k + d * v) / Fintype.card I := by
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination d * v * hunit k
  simp_rw [split]
  rw [← Finset.sum_div, Finset.sum_add_distrib, htau, Finset.sum_const]
  simp only [Finset.card_univ, nsmul_eq_mul, zero_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- t = f * a^2, f = 1/100.  This directly compares the two envelopes
in Section 5.2 once the moment and Gaussian estimates have been supplied. -/
theorem constants (t : ℝ) (hp : 0 < t) (ht : t ≤ 1 / 2500) :
    let v := (1 - (85/100)*(931/1000)*t)^2 + (85/100)^2*(10676/10000)*t
    let e := (85/100)*(45/10000)*t
    let m2 := (25/36)*t
    (Real.sqrt v + e)^2 ≤ 1 - (79/100)*t ∧
    1 - (79/100)*t < 1 - (70/100)*t ∧
    1 - (70/100)*t < 1 - m2*(1+m2) := by
  intro v e m2
  have ht2 : t*t ≤ t/2500 := by nlinarith
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 - (81/100)*t := by unfold v; nlinarith only [ht2, hp]
  have hs : Real.sqrt v ≤ 1 := by
    nlinarith only [Real.sq_sqrt hv, hv', hp]
  have he : 0 ≤ e := by unfold e; positivity
  have hc : 2*Real.sqrt v*e ≤ 2*e := by nlinarith
  have he2 : 2*e + e^2 < t/100 := by unfold e; nlinarith only [ht2,hp]
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith only [Real.sq_sqrt hv,hv',hc,he2,hp]
  · unfold m2
    nlinarith only [ht2,hp]

#print axioms correctBias
#print axioms constants
end Sprint
