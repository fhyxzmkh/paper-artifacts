import V8Math.CapDecay

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k δ q u v A : ℝ} {f : ℝ → ℂ}

theorem capD_from_endpoints (hk : 2 ≤ k) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : MemLp f 2 standardG) (hm : (∫ y, f y ∂standardG) = 0)
    (hA : 0 ≤ A) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hx : capD f k ≤ u*A) (hy : capD f (k+1) ≤ v*A) :
    capD f (k+δ) ≤ ((k+δ)/(k^(1-δ)*(k+1)^δ)*(u^(1-δ)*v^δ))*A := by
  have hk' : 0 < k := by linarith
  have hi := capD_interpolate hk hd hu hf hm
  refine hi.trans ?_
  have hl := mul_le_mul (Real.rpow_le_rpow (capD_nonneg _ _) hx (sub_nonneg.mpr hu))
    (Real.rpow_le_rpow (capD_nonneg _ _) hy hd) (Real.rpow_nonneg (capD_nonneg _ _) _)
    (Real.rpow_nonneg (mul_nonneg hu0 hA) _)
  rw [Real.mul_rpow hu0 hA,Real.mul_rpow hv0 hA,mul_mul_mul_comm (u^(1-δ)) _ _ _,
    ← Real.rpow_add_of_nonneg hA (sub_nonneg.mpr hu) hd,sub_add_cancel,Real.rpow_one] at hl
  rw [mul_assoc _ (u ^ (1-δ) * v ^ δ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem interpolate_floor {P : ℝ → Prop} (hq : 2 ≤ q)
    (step : ∀ (k : ℕ), 2 ≤ k → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → P (k+δ)) : P q := by
  have hk : 2 ≤ ⌊q⌋₊ := Nat.le_floor (by norm_num; exact hq)
  have hd := sub_nonneg.mpr (Nat.floor_le (by linarith : 0 ≤ q))
  have h := step _ hk (q-⌊q⌋₊) hd (by linarith [Nat.lt_floor_add_one q])
  rwa [add_sub_cancel] at h

theorem capD_envelope (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) (h2 : capD f 2 ≤ A)
    (h3 : ∀ k : ℕ, 3 ≤ k → capD f k ≤ 0.9*A) : capD f q ≤ A := by
  have hA := (capD_nonneg _ _).trans h2
  apply interpolate_floor (P := fun x => capD f x ≤ A) hq
  intro k hk δ hd hu
  have hy : capD f (k+1:ℝ) ≤ 0.9*A := by simpa using h3 (k+1) (by omega)
  by_cases he : k=2
  · subst k
    push_cast at hy ⊢
    have hi := capD_from_endpoints (le_refl (2:ℝ)) hd hu hf hm hA zero_le_one
      (by norm_num : (0:ℝ) ≤ 0.9) (by simpa using h2) hy
    exact hi.trans (mul_le_of_le_one_left hA (capD_prefactor_two hd))
  · have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hi := capD_from_endpoints (by linarith : 2 ≤ (k:ℝ)) hd hu hf hm hA
      (by norm_num : (0:ℝ) ≤ 0.9) (by norm_num : (0:ℝ) ≤ 0.9) (h3 k (by omega)) hy
    exact hi.trans (mul_le_of_le_one_left hA (capD_prefactor_three hk' hd hu))

theorem capD_uniform (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) (hi : ∀ k : ℕ, 2 ≤ k → capD f k ≤ A) :
    capD f q ≤ Real.exp (1/32)*A := by
  have hA := (capD_nonneg _ _).trans (hi 2 le_rfl)
  apply interpolate_floor (P := fun x => capD f x ≤ Real.exp (1/32)*A) hq
  intro k hk δ hd hu
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := capD_from_endpoints hk' hd hu hf hm hA zero_le_one zero_le_one
    (by simpa using hi k hk) (by simpa using hi (k+1) (by omega))
  simp only [Real.one_rpow,mul_one] at h
  have he := capD_prefactor (by linarith : 0 < (k:ℝ)) hd hu
  exact h.trans (mul_le_mul_of_nonneg_right (he.trans (Real.exp_le_exp.mpr
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith)))) hA)

end
end V8.RealModel
