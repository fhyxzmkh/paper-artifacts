import V8Math.PathProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {U : I → J → ℝ} {d : I → ℝ}

/-- Diagonal domination of the Gram matrix, stated as a quadratic form. -/
def GramBound (U : I → J → ℝ) (d : I → ℝ) :=
  ∀ w : I → ℝ, (∑ i, ∑ k, w i * w k * rowRead (U i) (U k)) ≤ ∑ i, d i * w i ^ 2

theorem gram_mix (U : I → J → ℝ) (w : I → ℝ) :
    (∑ i, ∑ k, w i * w k * rowRead (U i) (U k)) = vectorEnergy (rowMix U w) := by
  rw [vectorEnergy,rowRead_mix,rowRead]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowRead_symm (U i),rowRead_mix,rowRead,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rowRead_symm (U k)]
  ring

theorem GramBound.scale (h : GramBound U d) (a : I → ℝ) :
    GramBound (fun i => a i • U i) (fun i => d i*a i^2) := by
  intro w
  have he (i k : I) :
      w i*w k*rowRead (a i • U i) (a k • U k) = w i*a i*(w k*a k)*rowRead (U i) (U k) := by
    rw [rowRead_scale,rowRead_snd_scale];ring
  simp_rw [he]
  refine (h (fun i => w i*a i)).trans_eq ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem GramBound.power (h : GramBound U d) (hu : ∀ i, rowRead (U i) (U i) = 1)
    (n : ℕ) (hn : 0 < n) (w : I → ℝ) :
    (∑ i, ∑ k, w i*w k*rowRead (U i) (U k)^n) ≤ ∑ i, d i*w i^2 := by
  induction n,hn using Nat.le_induction generalizing w with
  | base => simpa only [pow_one] using h w
  | succ n _ ih =>
    have he (i k : I) :
        w i*w k*rowRead (U i) (U k)^(n+1) =
        ∑ j, w i*U i j*(w k*U k j)*rowRead (U i) (U k)^n := by
      rw [pow_succ,← mul_assoc]
      conv_lhs => arg 2;unfold rowRead
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    rw [show (∑ i, ∑ k, ∑ j, w i*U i j*(w k*U k j)*rowRead (U i) (U k)^n) =
        ∑ j, ∑ i, ∑ k, w i*U i j*(w k*U k j)*rowRead (U i) (U k)^n by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => ih (fun i => w i*U i j))).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_pow,← Finset.mul_sum]
    rw [← vectorEnergy_eq,vectorEnergy,hu,mul_one]

end
end V8.RealModel
