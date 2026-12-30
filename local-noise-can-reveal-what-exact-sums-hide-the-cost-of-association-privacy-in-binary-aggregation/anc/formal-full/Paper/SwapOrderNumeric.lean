import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

open scoped BigOperators

private theorem sqrt_pow_eq_rpow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (Real.sqrt x)^k = x^((k : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

theorem projection_cumulant_scale_inv {n : ℝ} (hn : 0 < n) (k : ℕ) :
    (n/2*(Real.sqrt n)⁻¹^k)⁻¹ = 2*n^((k : ℝ)/2-1) := by
  rw [inv_pow, sqrt_pow_eq_rpow _ hn.le, Real.rpow_sub hn, Real.rpow_one]
  have hk := (Real.rpow_pos_of_pos hn ((k : ℝ)/2)).ne'
  field_simp

theorem projection_cumulant_unscale {n S E B K U : ℝ} (hn : 0 < n) {k L : ℕ}
    (h :
      (n/2*(Real.sqrt n)⁻¹^k)*U ≤
        (k.factorial : ℝ)*K^L * (E + 4*(n/2)*B^(L+1)*((Real.sqrt n)⁻¹*S)^(L+1))) :
    U ≤ (k.factorial : ℝ) * K^L *
      (2*E*n^((k : ℝ)/2-1) + 4*(B*S)^(L+1)*n^(((k : ℝ)-(L : ℝ)-1)/2)) := by
  have hscale : 0 < n/2*(Real.sqrt n)⁻¹^k := by positivity
  apply (mul_le_mul_iff_of_pos_left hscale).mp
  refine h.trans_eq ?_
  have hsqrt : ((Real.sqrt n)⁻¹)^(L+1) = n^(-((L+1 : ℕ) : ℝ)/2) := by
    rw [inv_pow, sqrt_pow_eq_rpow _ hn.le, ← Real.rpow_neg hn.le]
    congr 1
    ring
  have hprod₁ : n^((k : ℝ)/2-1) * (n/2*(Real.sqrt n)⁻¹^k) = 1/2 := by
    have hh : n^((k : ℝ)/2-1) = (1/2)*(n/2*(Real.sqrt n)⁻¹^k)⁻¹ := by
      rw [projection_cumulant_scale_inv hn]
      ring
    rw [hh, mul_assoc, inv_mul_cancel₀ hscale.ne', mul_one]
  have hprod₂ : n^(((k : ℝ)-(L : ℝ)-1)/2) * (n/2*(Real.sqrt n)⁻¹^k) =
      (n/2) * n^(-((L+1 : ℕ) : ℝ)/2) := by
    rw [inv_pow, sqrt_pow_eq_rpow _ hn.le, ← Real.rpow_neg hn.le]
    rw [mul_left_comm, ← Real.rpow_add hn]
    congr 2
    push_cast
    ring
  calc
    _ = (k.factorial : ℝ) * K^L *
      (2*E*(1/2 : ℝ) + 4*(B^(L+1)*S^(L+1))*((n/2)*n^(-((L+1 : ℕ) : ℝ)/2))) := by
      rw [mul_pow, hsqrt]
      ring
    _ = _ := by rw [← hprod₁, ← hprod₂, mul_pow]; ring

theorem swap_growing_order_arithmetic {n D K B E U : ℝ} {h k : ℕ}
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hh : 1 ≤ h) (hk : k ≤ h)
    (hU : U ≤ (k.factorial : ℝ) * K^(64*h) *
      (2*E*D*n^((k : ℝ)/2-1) +
        4*B^(64*h+1)*n^(((k : ℝ)-(64*h : ℕ)-1)/2))) :
    U ≤ (max (2*E) 4 * K^64 * B^65)^h * (h : ℝ)^h *
      (n^((h : ℝ)/2-1)*D + n^(-(31 : ℝ)*(h : ℝ))) := by
  let M := max (2*E) 4
  let C := M*K^64*B^65
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _)
  have hm : M ≤ M^h := by
    simpa only [pow_one] using (pow_le_pow_right₀ hM hh)
  have hC : C^h = M^h*K^(64*h)*B^(65*h) := by unfold C; simp [mul_pow, pow_mul]
  have hB₁ : 1 ≤ B^(65*h) := one_le_pow₀ hB
  have hB₂ : B^(64*h+1) ≤ B^(65*h) := pow_le_pow_right₀ hB (by omega)
  have hK₀ : 0 ≤ K^(64*h) := by positivity
  have hweight₁ : K^(64*h)*(2*E) ≤ C^h := by
    rw [hC]
    calc
      _ ≤ K^(64*h)*M^h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hm) hK₀
      _ = M^h*K^(64*h) := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hB₁
  have hweight₂ : K^(64*h)*(4*B^(64*h+1)) ≤ C^h := by
    rw [hC]
    calc
      _ ≤ K^(64*h)*(M^h*B^(65*h)) := mul_le_mul_of_nonneg_left
        (mul_le_mul ((le_max_right _ _).trans hm) hB₂ (by positivity) (by positivity)) hK₀
      _ = _ := by ring
  have hkn : (k : ℝ) ≤ h := by exact_mod_cast hk
  have hn₀ : 0 < n := by linarith
  have ht₁ : n^((k : ℝ)/2-1) ≤ n^((h : ℝ)/2-1) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have ht₂ : n^(((k : ℝ)-(64*h : ℕ)-1)/2) ≤ n^(-(31 : ℝ)*(h : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hf : (k.factorial : ℝ) ≤ (h : ℝ)^h := by
    exact_mod_cast (Nat.factorial_le hk).trans (Nat.factorial_le_pow h)
  refine hU.trans ?_
  calc
    _ = (k.factorial : ℝ) * (K^(64*h)*(2*E) * (D*n^((k : ℝ)/2-1)) +
        K^(64*h)*(4*B^(64*h+1))*n^(((k : ℝ)-(64*h : ℕ)-1)/2)) := by ring
    _ ≤ (k.factorial : ℝ) * (C^h*(D*n^((h : ℝ)/2-1)) + C^h*n^(-(31 : ℝ)*(h : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact add_le_add (mul_le_mul hweight₁ (mul_le_mul_of_nonneg_left ht₁ hD)
        (by positivity) (by positivity)) (mul_le_mul hweight₂ ht₂ (by positivity) (by positivity))
    _ = C^h*(k.factorial : ℝ)*(n^((h : ℝ)/2-1)*D+n^(-(31 : ℝ)*(h : ℝ))) := by ring
    _ ≤ _ := by
      change _ ≤ C^h * (h : ℝ)^h * _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)

end Paper

