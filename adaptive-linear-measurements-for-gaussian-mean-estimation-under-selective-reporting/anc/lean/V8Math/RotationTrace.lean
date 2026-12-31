import V8Math.JointRows

open Real
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem zRows_leverage (b : κ → ι → ℝ) (i : ι) :
    leverage (zRows b) (some i) = leverage b i - (atten b * shiftVector b i)^2 := by
  have eq (j : κ) :
      zRows b j (some i)^2 = b j i ^ 2 -
        (2*shrink b*shiftVector b i)*(shiftSlope b j*b j i) +
        (shrink b*shiftVector b i)^2 * shiftSlope b j^2 := by
    simp only [zRows,appendReal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold leverage
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change _ - _ * shiftVector b i + _ * shiftPower b = _
  linear_combination (shiftVector b i)^2 * shrink_orthogonal b

theorem jointRows_leverage (b : κ → ι → ℝ) (i : ι) :
    leverage (jointRows b) (some i) = leverage b i := by
  rw [leverage,Fintype.sum_option]
  change ((-atten b)*shiftVector b i)^2 + leverage (zRows b) (some i) = leverage b i
  rw [zRows_leverage]
  ring

theorem zRows_gaussian_leverage (b : κ → ι → ℝ) :
    leverage (zRows b) none = 1-atten b^2 := by
  unfold leverage
  simp only [zRows,appendReal,mul_pow,← Finset.mul_sum]
  change atten b^2 * shiftPower b = _
  linear_combination atten_eq b

theorem zRows_trace {b : κ → ι → ℝ} (ho : OrthoRows b) :
    (∑ i, leverage (zRows b) (some i)) = Fintype.card κ - 1 + atten b^2 := by
  have h := leverage_trace (zRows_ortho ho)
  rw [Fintype.sum_option,zRows_gaussian_leverage] at h
  linarith

theorem jointRows_trace {b : κ → ι → ℝ} (ho : OrthoRows b) :
    (∑ i, leverage (jointRows b) (some i)) = (Fintype.card κ:ℝ) := by
  simp_rw [jointRows_leverage]
  exact leverage_trace ho

/-- Only sample columns are subject to the half-leverage cap. -/
theorem projection_caps {b : κ → ι → ℝ} (hc : ∀ i, leverage b i ≤ 1/2) (i : ι) :
    leverage (zRows b) (some i) ≤ 1/2 ∧ leverage (jointRows b) (some i) ≤ 1/2 := by
  rw [zRows_leverage,jointRows_leverage]
  exact ⟨(sub_le_self _ (sq_nonneg _)).trans (hc i),hc i⟩

end
end V8.RealModel
