import Paper.SwapTaylor

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set

private theorem norm_normalized_derivative_le {f : ℝ → ℂ} {x R : ℝ} {k : ℕ}
    (hR : 0 ≤ R) (hx : 1/2 ≤ ‖f x‖) (hd : ‖iteratedDeriv k f x‖ ≤ R) :
    ‖iteratedDeriv k f x / (f x*(k.factorial : ℂ))‖ ≤ 2*R := by
  rw [norm_div, norm_mul, Complex.norm_natCast]
  have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hx' : (1/2 : ℝ) ≤ ‖f x‖*(k.factorial : ℝ) := hx.trans
    (le_mul_of_one_le_right (norm_nonneg _) hk)
  calc
    _ ≤ R / (‖f x‖ * (k.factorial : ℝ)) := div_le_div_of_nonneg_right hd (by positivity)
    _ ≤ R / (1/2) := div_le_div_of_nonneg_left hR (by norm_num) hx'
    _ = _ := by ring

private theorem geometric_sum_recurrence (b : ℝ) (n : ℕ) :
    1 + b * (∑ j ∈ Finset.range n, (1+b)^j) = (1+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih

theorem norm_logTaylorCoefficient_le {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {x R : ℝ} {k : ℕ}
    (hR : 0 ≤ R) (hx : f x ∈ Complex.slitPlane)
    (hhalf : 1/2 ≤ ‖f x‖) (hk : 0 < k)
    (hder : ∀ j : ℕ, 0 < j → j ≤ k → ‖iteratedDeriv j f x‖ ≤ R) :
    ‖logTaylorCoefficient f k x‖ ≤ (2*R)*(1+2*R)^(k-1) := by
  let b := 2*R
  have hb : 0 ≤ b := by unfold b; positivity
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ n =>
      let B (j : ℕ) := iteratedDeriv j f x / (f x*(j.factorial : ℂ))
      let a (j : ℕ) := logTaylorCoefficient f j x
      let d (i : ℕ) := (((n-i : ℕ) : ℂ) / ((n+1 : ℕ) : ℂ))
      have hbnd (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ n+1) : ‖B j‖ ≤ b :=
        norm_normalized_derivative_le hR hhalf (hder j hj₀ hj)
      have heq : a (n+1) = B (n+1) - ∑ i ∈ Finset.range n, d i * B (i+1) * a (n-i) :=
        eq_sub_of_add_eq (logTaylorCoefficient_recurrence hf hx n).symm
      have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
          ‖d i * B (i+1) * a (n-i)‖ ≤ b * (b*(1+b)^(n-i-1)) := by
        have hi' := Finset.mem_range.mp hi
        have hd : ‖d i‖ ≤ 1 := by
          unfold d
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
          exact_mod_cast (show n-i ≤ n+1 by omega)
        have ha : ‖a (n-i)‖ ≤ b*(1+b)^(n-i-1) :=
          ih (n-i) (by omega) (by omega) (fun j hj₀ hj => hder j hj₀ (by omega))
        rw [norm_mul, norm_mul]
        calc
          _ ≤ (1*b)*(b*(1+b)^(n-i-1)) := mul_le_mul
            (mul_le_mul hd (hbnd (i+1) (by omega) (by omega)) (norm_nonneg _) zero_le_one)
            ha (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hgeom : ∑ i ∈ Finset.range n, b*(b*(1+b)^(n-i-1)) =
          b * (b * (∑ i ∈ Finset.range n, (1+b)^i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show n-(n-1-i)-1 = i by omega]
      change ‖a (n+1)‖ ≤ b*(1+b)^n
      rw [heq]
      calc
        _ ≤ ‖B (n+1)‖ + ‖∑ i ∈ Finset.range n, d i * B (i+1) * a (n-i)‖ := norm_sub_le _ _
        _ ≤ b + ∑ i ∈ Finset.range n, b*(b*(1+b)^(n-i-1)) :=
          add_le_add (hbnd _ (by omega) le_rfl) ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
        _ = _ := by rw [hgeom]; linear_combination b * geometric_sum_recurrence b n

theorem norm_logTaylorCoefficient_le_exp {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {x R : ℝ} {k : ℕ}
    (hR : 0 ≤ R) (hx : f x ∈ Complex.slitPlane)
    (hhalf : 1/2 ≤ ‖f x‖) (hk : 0 < k)
    (hder : ∀ j : ℕ, 0 < j → j ≤ k → ‖iteratedDeriv j f x‖ ≤ R) :
    ‖logTaylorCoefficient f k x‖ ≤ (1+2*R)^k := by
  calc
    _ ≤ (2*R)*(1+2*R)^(k-1) := norm_logTaylorCoefficient_le hf hR hx hhalf hk hder
    _ ≤ (1+2*R)*(1+2*R)^(k-1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← pow_succ', show (k-1)+1 = k by omega]

theorem complexLog_taylor_remainder {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {R S x : ℝ} (hR : 0 ≤ R)
    (hS : 0 < S) (hx : x ∈ Icc 0 S) (L : ℕ)
    (hslit : ∀ s ∈ Icc 0 S, f s ∈ Complex.slitPlane)
    (hhalf : ∀ s ∈ Icc 0 S, 1/2 ≤ ‖f s‖)
    (hder : ∀ s ∈ Icc 0 S, ∀ j : ℕ, 0 < j → j ≤ L+1 → ‖iteratedDeriv j f s‖ ≤ R) :
    ‖Complex.log (f x) -
      ∑ k ∈ Finset.range (L+1), logTaylorCoefficient f k 0 * (x : ℂ)^k‖ ≤
      (2*(1+2*R))^(L+1) * x^(L+1) := by
  let g (s : ℝ) := Complex.log (f s)
  let c := 1+2*R
  have hc : 0 ≤ c := by unfold c; positivity
  have hcd (s : ℝ) (hs : s ∈ Icc 0 S) :
      ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) g s :=
    comp_log_contDiffAt hf (hslit s hs)
  have hC : ContDiffOn ℝ (L+1) g (Icc 0 S) :=
    fun s hs => (hcd s hs).contDiffWithinAt.of_le (by simp)
  have hu : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have hder' (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖iteratedDerivWithin (L+1) g (Icc 0 S) s‖ ≤ c^(L+1)*((L+1).factorial : ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hcd s hs).of_le (by simp)) hs]
    have hh := norm_logTaylorCoefficient_le_exp hf hR (hslit s hs) (hhalf s hs)
      (Nat.succ_pos L) (hder s hs)
    unfold logTaylorCoefficient at hh
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at hh
    exact hh
  have h := taylor_mean_remainder_bound hC hx hder'
  have he : taylorWithinEval g L (Icc 0 S) 0 x =
      ∑ k ∈ Finset.range (L+1), logTaylorCoefficient f k 0 * (x : ℂ)^k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hcd 0 hz).of_le (by simp)) hz,
      logTaylorCoefficient, Complex.real_smul]
    simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_pow, div_eq_mul_inv]
    change (↑k.factorial : ℂ)⁻¹ * ↑x ^ k * iteratedDeriv k g 0 =
      iteratedDeriv k g 0 * (↑k.factorial : ℂ)⁻¹ * ↑x ^ k
    ring
  rw [he, sub_zero] at h
  refine h.trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac : (L.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  have heq : c^(L+1)*(((L+1 : ℕ) : ℝ)*(L.factorial : ℝ))*x^(L+1) / (L.factorial : ℝ) =
      ((L+1 : ℕ) : ℝ)*c^(L+1)*x^(L+1) := by field_simp
  rw [heq, mul_pow]
  have hL : (((L+1 : ℕ) : ℝ)) ≤ 2^(L+1) := by
    exact_mod_cast (show L+1 ≤ (2 : ℕ)^(L+1) from Nat.lt_two_pow_self.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity))
    (pow_nonneg hx.1 _)

end Paper

