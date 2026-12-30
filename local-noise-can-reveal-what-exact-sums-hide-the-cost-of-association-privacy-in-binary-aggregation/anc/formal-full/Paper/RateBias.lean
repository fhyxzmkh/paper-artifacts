import Paper.UpperOrder

set_option autoImplicit false

namespace Paper

noncomputable def rateBias (n T : ℕ) (δ ξ : ℝ) : ℝ := Real.sqrt (ξ * rateTarget n T δ)

theorem rateBias_specs {n T : ℕ} {δ ξ K g : ℝ} (hn : 2 ≤ n) (hT : 0 < T)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (hK : ξ*K ≤ 1/16) (hg : g^2*(T : ℝ)*momentOrder n T δ ≤ K) :
    rateBias n T δ ξ ∈ Set.Icc (-1 : ℝ) 1 ∧
      (rateBias n T δ ξ)^2 = ξ * rateTarget n T δ ∧
      Real.sqrt ((n : ℝ)*(rateBias n T δ ξ*g)^2) ≤ 1/4 := by
  let J := momentOrder n T δ
  let r := rateTarget n T δ
  let b := rateBias n T δ ξ
  have hJ : 1 ≤ J := (momentOrder_bounds hn hT hδ₀ hδ₁).1
  have hR : 0 ≤ r := le_min (by norm_num) (by positivity)
  have hR₁ : r ≤ 1 := min_le_left _ _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b^2 = ξ*r := Real.sq_sqrt (mul_nonneg hξ.le hR)
  have hb₁ : b ≤ 1 := by
    have hrle : ξ*r ≤ (1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hR₁ hξ.le).trans (by simpa only [mul_one] using hξ₁)
    change Real.sqrt (ξ*r) ≤ 1
    have h := Real.sqrt_le_sqrt hrle
    simpa only [Real.sqrt_one] using h
  refine ⟨⟨by linarith,hb₁⟩,hb₂,?_⟩
  have hrn : (n : ℝ)*r ≤ (T : ℝ)*J := by
    have H : r ≤ (T : ℝ)*J/n := min_le_right _ _
    simpa only [mul_comm (n : ℝ) r] using (le_div_iff₀ hnR).mp H
  have he :
      (n : ℝ)*(b*g)^2 ≤ 1/16 := by
    rw [mul_pow, hb₂]
    calc
      _ = ξ * (((n : ℝ)*r)*g^2) := by ring
      _ ≤ ξ * (((T : ℝ)*J)*g^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrn (sq_nonneg _)) hξ.le
      _ = ξ * (g^2*(T : ℝ)*J) := by ring
      _ ≤ ξ*K := mul_le_mul_of_nonneg_left hg hξ.le
      _ ≤ _ := hK
  exact (Real.sqrt_le_sqrt he).trans_eq (by norm_num)

theorem rateBias_empirical_transfer {n T : ℕ} {δ ξ : ℝ} (hn : 2 ≤ n) (hT : 0 < T)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hξ : 0 < ξ) (hN : 8 ≤ ξ * (n : ℝ))
    (hT' : 8 ≤ ξ * (T : ℝ)) :
    ξ / 32 * rateTarget n T δ ≤ (rateBias n T δ ξ)^2 / 16 - 1 / (4 * (n : ℝ)) := by
  let J := momentOrder n T δ
  let r := rateTarget n T δ
  have hJ : 1 ≤ J := (momentOrder_bounds hn hT hδ₀ hδ₁).1
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 ≤ r := le_min (by norm_num) (by positivity)
  have hnF : (n : ℝ) * r = min (n : ℝ) ((T : ℝ) * J) := by
    change (n : ℝ) * min 1 ((T : ℝ)*J/n) = min (n : ℝ) ((T : ℝ)*J)
    rw [mul_min_of_nonneg _ _ hnR.le, mul_one, mul_div_cancel₀ ((T : ℝ)*J) hnR.ne']
  have hb2 : (rateBias n T δ ξ)^2 = ξ*r := Real.sq_sqrt (mul_nonneg hξ.le hr)
  have hN' : 8 ≤ ξ * ((T : ℝ)*J) := hT'.trans
    (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ hTR.le) hξ.le)
  have hlow : 8 ≤ ξ * ((n : ℝ)*r) := by
    rw [hnF, mul_min_of_nonneg _ _ hξ.le]
    exact le_min hN hN'
  change ξ / 32 * r ≤ _ 
  rw [hb2]
  apply (le_of_mul_le_mul_right ?_ hnR)
  have hn₀ : (n : ℝ) ≠ 0 := hnR.ne'
  field_simp
  nlinarith only [hlow]

end Paper
