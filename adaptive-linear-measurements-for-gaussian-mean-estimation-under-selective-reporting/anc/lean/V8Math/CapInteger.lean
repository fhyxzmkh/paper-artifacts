import V8Math.PowerTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℂ}

def capPhi (f : ℝ → ℂ) (q : ℝ) :=
  ∫ z, ‖1+scalarTransform f (z/(√q:ℂ))‖^(2*q) ∂complexG

def capD (f : ℝ → ℂ) (q : ℝ) := √(capPhi f q - 1)

theorem integerPower_energy (k : ℕ) (hf : MemLp f 2 standardG) :
    capPhi f k = ‖unitFock + powerTail k hf‖^2 := by
  let e := MeasurableEquiv.funUnique Unit ℂ
  have hi : MeasurePreserving e (complexRows Unit) complexG :=
    measurePreserving_eval (fun _ : Unit => complexG) ()
  rw [capPhi,← hi.integral_comp',← complexLp_energy]
  apply integral_congr_ae
  filter_upwards [powerTail_ae k hf] with z hz
  rw [hz,norm_pow,← pow_mul,Nat.mul_comm k 2,← Real.rpow_natCast]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem capD_eq_tail (k : ℕ) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) : capD f k = ‖powerTail k hf‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (powerTail_orthogonal k hf hm)
  simp only [← sq,unitFock_norm] at he
  rw [capD,integerPower_energy k hf,he,add_sub_cancel_left,Real.sqrt_sq (norm_nonneg _)]

theorem cap_integer_sum (k : ℕ) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    capD f k ≤ ∑ j ∈ Finset.Icc 1 k, (k.choose j:ℝ)*avgMagnitude f ((j:ℝ)/k)^j := by
  rw [capD_eq_tail k hf hm]
  have he : Finset.Icc 1 k = Finset.Ico 1 (k+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [he,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simpa only [Nat.add_comm 1] using powerTail_bound k hf

/-- Equation (capinteger) for complex perturbations of mean zero. -/
theorem cap_integer {k : ℕ} (hk : 2 ≤ k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    capD f k ≤ k*avgMagnitude f (1/k) +
      ∑ j ∈ Finset.Icc 2 k, (k.choose j:ℝ)*avgMagnitude f ((j:ℝ)/k)^j := by
  have he : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have h := cap_integer_sum k hf hm
  rw [he,Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 k),Nat.choose_one_right,Nat.cast_one,
    pow_one] at h
  exact h

end
end V8.RealModel
