import V8Math.PartialFock

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℂ} {k : ℕ}

def powerTail (k : ℕ) (hf : MemLp f 2 standardG) : FockL2 Unit :=
  ∑ j ∈ Finset.range k, (k.choose (j+1):ℂ) • partialFock k (j+1) hf

theorem powerTail_orthogonal (k : ℕ) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) : inner ℂ unitFock (powerTail k hf) = 0 := by
  rw [powerTail,inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_smul_right,partialFock_centered (Nat.succ_pos j) (Finset.mem_range.mp hj) hf hm,
    mul_zero]

theorem powerTail_bound (k : ℕ) (hf : MemLp f 2 standardG) :
    ‖powerTail k hf‖ ≤
      ∑ j ∈ Finset.range k, (k.choose (j+1):ℝ) * avgMagnitude f (((j+1:ℕ):ℝ)/k)^(j+1) := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (partialFock_bound (Nat.succ_pos j)
    (Finset.mem_range.mp hj) hf) (by positivity)

theorem powerTail_ae (k : ℕ) (hf : MemLp f 2 standardG) :
    (fun z => (unitFock + powerTail k hf) z) =ᵐ[complexRows Unit]
      fun z => (1 + scalarTransform f (z ()/(√(k:ℝ):ℂ)))^k := by
  let g := fun j : ℕ => (k.choose (j+1):ℂ) • partialFock k (j+1) hf
  have he (j : ℕ) : ∀ᵐ z ∂complexRows Unit, j ∈ Finset.range k →
      g j z = (k.choose (j+1):ℂ) * (scalarTransform f (z ()/(√(k:ℝ):ℂ)))^(j+1) := by
    by_cases hj : j ∈ Finset.range k
    · have h := partialFock_ae (show j+1 ≤ k from Finset.mem_range.mp hj) hf
      filter_upwards [Lp.coeFn_smul (k.choose (j+1):ℂ) (partialFock k (j+1) hf),h] with z hz h'
      intro _
      simp only [g,hz,Pi.smul_apply,h',smul_eq_mul]
    · exact ae_of_all _ fun _ h => False.elim (hj h)
  have hs : (fun z => powerTail k hf z) =ᵐ[complexRows Unit] fun z => ∑ j ∈ Finset.range k, g j z := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range k) g] with z hz
    rw [Finset.sum_apply] at hz
    exact hz
  filter_upwards [Lp.coeFn_add unitFock (powerTail k hf),unitFock_ae,hs,ae_all_iff.mpr he]
    with z hz h0 h1 h2
  rw [hz,Pi.add_apply,h0,h1,add_comm 1 (scalarTransform _ _),add_pow,Finset.sum_range_succ']
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [h2 j hj,mul_comm]

end
end V8.RealModel
