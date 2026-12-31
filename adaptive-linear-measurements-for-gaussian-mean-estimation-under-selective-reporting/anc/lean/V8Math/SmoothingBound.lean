import V8Math.GaussianAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℝ} {a b : ℝ}

theorem normalCoeff_n_le (hf : MemLp f 2 standardG) (n : ℕ) :
    normalCoeff hf n ^ 2 ≤ ∫ y, f y^2 ∂standardG := by
  have hs := normalCoeff_parseval hf
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun _ _ => sq_nonneg _)

theorem normalCoeff_even_two (hf : MemLp f 2 standardG) {g : ℝ → ℝ}
    (hg : MemLp g 2 standardG) (he : ∀ z, g z = (f z + f (-z))/2) :
    normalCoeff hg 2 = normalCoeff hf 2 := by
  have h0 : (-1:ℝ)^2+0^2 = 1 := by norm_num
  have h1 : gaussianAverage (-1) 0 f = fun z => f (-z) := by
    funext z
    simp [gaussianAverage]
  have e : normalCoeff hg =
      fun n => (normalCoeff hf n + normalCoeff (gaussianAverage_lp h0 hf) n)/2 := by
    apply tiltSeries_unique (normalCoeff_transform hg)
    intro t
    have ht := shiftLikelihood_lp t
    have i₁ : Integrable (fun z => f z * shiftLikelihood t z) standardG := hf.integrable_mul ht
    have i₂ : Integrable (fun z => gaussianAverage (-1) 0 f z * shiftLikelihood t z) standardG :=
      (gaussianAverage_lp h0 hf).integrable_mul ht
    have e' (z) : g z * shiftLikelihood t z =
        (f z * shiftLikelihood t z + gaussianAverage (-1) 0 f z * shiftLikelihood t z)/2 := by
      rw [he,h1]
      ring
    simp_rw [e']
    rw [integral_div,integral_add i₁ i₂]
    apply (((normalCoeff_transform hf t).add
      (normalCoeff_transform (gaussianAverage_lp h0 hf) t)).div_const 2).congr_fun
    intro n
    ring
  rw [e,gaussianAverage_coeff h0 hf]
  ring

theorem gaussianAverage_centered_bound (hab : a^2+b^2=1) (hf : MemLp f 2 standardG)
    (h₀ : (∫ y, f y ∂standardG) = 0) (h₁ : (∫ y, y*f y ∂standardG) = 0) :
    (∫ y, gaussianAverage a b f y ^ 2 ∂standardG) ≤
      (a^2)^3 * (∫ y, f y^2 ∂standardG) + ((a^2)^2-(a^2)^3)*normalCoeff hf 2 ^2 := by
  have h0 := (normalCoeff_zero hf).trans h₀
  have h1 := (normalCoeff_one hf).trans h₁
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hs := gaussianAverage_parseval hab hf
  have hu := ((normalCoeff_parseval hf).mul_left ((a^2)^3)).add
    (hasSum_ite_eq (2:ℕ) (((a^2)^2-(a^2)^3)*normalCoeff hf 2 ^2))
  rw [← hs.tsum_eq,← hu.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hu.summable
  intro n
  by_cases hn : 3 ≤ n
  · rw [ite_eq_right (show n ≠ 2 by omega),add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg a) ha hn) (sq_nonneg _)
  · have hh : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hh with rfl|rfl|rfl
    · simp [h0]
    · simp [h1]
    · rw [ite_eq_left rfl]; linarith

theorem gaussianAverage_even_bound (hab : a^2+b^2=1) (hf : MemLp f 2 standardG)
    (h₀ : (∫ y, f y ∂standardG) = 0) (h₁ : (∫ y, y*f y ∂standardG) = 0)
    {g : ℝ → ℝ} (hg : MemLp g 2 standardG) (he : ∀ z, g z = (f z + f (-z))/2) :
    (∫ y, gaussianAverage a b f y ^ 2 ∂standardG) ≤
      (a^2)^3 * (∫ y, f y^2 ∂standardG) + ((a^2)^2-(a^2)^3)*(∫ y, g y^2 ∂standardG) := by
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hu := sub_nonneg.mpr (pow_le_pow_of_le_one (sq_nonneg a) ha (by decide : 2 ≤ 3))
  apply (gaussianAverage_centered_bound hab hf h₀ h₁).trans
  rw [← normalCoeff_even_two hf hg he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (normalCoeff_n_le hg 2) hu)

end
end V8.RealModel
