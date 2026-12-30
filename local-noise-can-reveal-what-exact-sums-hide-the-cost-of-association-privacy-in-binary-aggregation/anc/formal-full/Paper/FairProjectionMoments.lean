import Paper.SwapNormalize
import Paper.CubeTail
import Paper.FairMixture

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set

variable {T : ℕ}

noncomputable def fairDirection (r : Row T) (t : Fin T) : ℝ :=
  sign (r t)/Real.sqrt T

theorem rowProjection_fairDirection (r y : Row T) :
    rowProjection (fairDirection r) y = normalizedSignSum (maskWith y r) := by
  simp only [rowProjection, fairDirection, normalizedSignSum, Finset.sum_div, sign_maskWith,
    div_mul_eq_mul_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (sign (r t)) (sign (y t))]

theorem uniformMean_maskWith (x : Row T) (f : Row T → ℝ) :
    uniformMean (fun y => f (maskWith x y)) = uniformMean f := by
  unfold uniformMean
  exact congrArg (fun X : ℝ => X / (Fintype.card (Row T) : ℝ))
    (Fintype.sum_equiv (maskEquiv x) (fun y => f (maskWith x y)) f (fun _ => rfl))

theorem uniform_normalizedSignSum_abs_moment_sqrt (hT : 0 < T) {K : ℕ} (hK : 0 < K) :
    uniformMean (fun y : Row T => |normalizedSignSum y|^K) ≤
      (2*Real.exp (1/2)*Real.sqrt K)^K := by
  let b := Real.sqrt (K : ℝ)
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hb : 0 < b := Real.sqrt_pos.mpr hK₀
  have hb₂ : b^2 = (K : ℝ) := Real.sq_sqrt hK₀.le
  have hfact : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hfac : (K.factorial : ℝ) ≤ b^K*b^K := by
    rw [← mul_pow, ← sq, hb₂]
    exact_mod_cast Nat.factorial_le_pow K
  have hpoint (y : Row T) : |normalizedSignSum y|^K ≤ b^K *
      (Real.exp (b*normalizedSignSum y)+Real.exp (-b*normalizedSignSum y)) := by
    let W := normalizedSignSum y
    have he : Real.exp (b*|W|) ≤ Real.exp (b*W)+Real.exp (-b*W) := by
      rcases le_total 0 W with h | h
      · rw [abs_of_nonneg h]
        linarith [Real.exp_nonneg (-b*W)]
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
        linarith [Real.exp_nonneg (b*W)]
    have ht := (div_le_iff₀ hfact).1 (Real.pow_div_factorial_le_exp (b*|W|)
      (mul_nonneg hb.le (abs_nonneg _)) K)
    rw [mul_pow] at ht
    apply (mul_le_mul_iff_of_pos_left (pow_pos hb K)).1
    exact ht.trans ((mul_le_mul he hfac (by positivity) (by positivity)).trans_eq (by ring))
  have h := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpoint y))
    (Nat.cast_nonneg (Fintype.card (Row T)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div] at h
  have hplus := uniformMean_exp_normalizedSignSum_le (T := T) hT b
  have hminus := uniformMean_exp_normalizedSignSum_le (T := T) hT (-b)
  rw [neg_sq] at hminus
  unfold uniformMean at hplus hminus ⊢
  apply h.trans
  calc
    _ ≤ b^K*(2*Real.exp (b^2/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hb.le _)
    _ ≤ b^K*((2 : ℝ)^K*(Real.exp (1/2))^K) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb.le _)
      rw [hb₂, ← Real.exp_natCast_mul, div_eq_mul_inv, one_div]
      have hp : (2 : ℝ) ≤ 2^K := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK)
      apply mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem uniformMean_fairDirection_projectionScale_power_top (Q : Channel T) {K : ℕ} (hK : 0 < K) :
    uniformMean (fun r : Row T => (projectionScale Q (fairDirection r) K)^K) =
      uniformMean (fun r : Row T => |normalizedSignSum r|^K) := by
  let M : ℝ := uniformMean (fun r : Row T => |normalizedSignSum r|^K)
  unfold uniformMean
  simp only [projectionScale_pow _ _ hK, rowProjection_fairDirection]
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.mul_sum, mul_div_assoc]
  have he (y : Row T) : (∑ r : Row T, |normalizedSignSum (maskWith y r)|^K) /
      (Fintype.card (Row T) : ℝ) = M :=
    uniformMean_maskWith y (fun r => |normalizedSignSum r|^K)
  simp only [he, ← Finset.sum_mul, uniformAverage_sum, one_mul]
  rfl

theorem uniformMean_fairDirection_projectionScale_power (Q : Channel T) (hT : 0 < T)
    {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) :
    uniformMean (fun r : Row T => (projectionScale Q (fairDirection r) K)^k) ≤
      (2*Real.exp (1/2)*Real.sqrt K)^k := by
  let q : ℝ := (k : ℝ)/(K : ℝ)
  let p : MaskLaw T := uniformMask T
  let g (r : Row T) := projectionScale Q (fairDirection r) K
  let c := 2*Real.exp (1/2)*Real.sqrt K
  have hg (r : Row T) : 0 ≤ g r := projectionScale_nonneg Q _ K
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hc : 0 ≤ c := by unfold c; positivity
  have hq : 0 ≤ q ∧ q ≤ 1 :=
    ⟨by unfold q; positivity, (div_le_one hK₀).2 (by exact_mod_cast hk)⟩
  have h (x : ℝ) (hx : 0 ≤ x) : (x^K)^q = x^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have he : (K : ℝ)*q = (k : ℝ) := by unfold q; field_simp
    rw [he, Real.rpow_natCast]
  have hJ := (Real.concaveOn_rpow hq.1 hq.2).le_map_sum
    (t := Finset.univ) (w := p.weight) (p := fun r => (g r)^K)
    (fun r _ => p.nonneg r) p.mass (fun r _ => Set.mem_Ici.mpr (pow_nonneg (hg r) _))
  simp only [smul_eq_mul, h _ (hg _)] at hJ
  have hp (f : Row T → ℝ) : (∑ r, p.weight r*f r) = uniformMean f := by
    simp only [p, uniformMask, one_div, inv_mul_eq_div, ← Finset.sum_div, uniformMean]
  rw [hp, hp] at hJ
  change uniformMean (fun r => (g r)^k) ≤ c^k
  refine hJ.trans ?_
  rw [show uniformMean (fun r => g r^K) = uniformMean (fun r : Row T => |normalizedSignSum r|^K)
    from uniformMean_fairDirection_projectionScale_power_top Q hK, ← h c hc]
  exact Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _))
    (uniform_normalizedSignSum_abs_moment_sqrt hT hK) hq.1

end Paper

