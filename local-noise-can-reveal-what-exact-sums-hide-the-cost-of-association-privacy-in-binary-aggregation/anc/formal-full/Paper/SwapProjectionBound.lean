import Paper.SwapCumulant
import Paper.SwapExtraction

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set

variable {A : Type*} [Fintype A]

def twoPairRealGap (u : Fin 4 → ℝ) : ℝ := u 0 + u 1 - (u 2 + u 3)

theorem norm_twoPairLogTaylorCoefficient_eq_cumulant (p : Fin 4 → A → ℝ) (z : A → ℝ)
    (hprob : ∀ i, ∑ a, p i a = 1) (k : ℕ) :
    ‖twoPairGap (fun i => logTaylorCoefficient (projectionCharacteristic (p i) z) k 0)‖ =
      |twoPairRealGap (fun i => projectionCumulant (p i) z k)| / (k.factorial : ℝ) := by
  have h :
      twoPairGap (fun i => logTaylorCoefficient (projectionCharacteristic (p i) z) k 0) =
        (Complex.I^k / (k.factorial : ℂ)) *
          (twoPairRealGap (fun i => projectionCumulant (p i) z k) : ℂ) := by
    simp only [twoPairGap, twoPairRealGap, projectionLogTaylorCoefficient_eq_cumulant _ _ (hprob _) _,
      Complex.ofReal_sub, Complex.ofReal_add, div_eq_mul_inv]
    ring
  rw [h, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs]
  ring

theorem projectionCumulant_gap_bound (p : Fin 4 → A → ℝ) (z : A → ℝ)
    (hprob : ∀ i, ∑ a, p i a = 1) (hp : ∀ i a, 0 ≤ p i a)
    {R S a w E : ℝ} (hR : 0 ≤ R) (hS : 0 < S) (ha : 0 < a)
    (hw : 0 ≤ w) (hE : 0 ≤ E) {L : ℕ} (hL : 0 < L)
    (hslit : ∀ i, ∀ s ∈ Icc 0 (a*S), projectionCharacteristic (p i) z s ∈ Complex.slitPlane)
    (hhalf : ∀ i, ∀ s ∈ Icc 0 (a*S), 1/2 ≤ ‖projectionCharacteristic (p i) z s‖)
    (hmom : ∀ i, ∀ j : ℕ, 0 < j → j ≤ L+1 → ∑ u, p i u * |z u|^j ≤ R)
    (hgap : ∀ s ∈ Icc 0 S, ‖(w : ℂ) * twoPairGap
      (fun i => Complex.log (projectionCharacteristic (p i) z (a*s)))‖ ≤ E)
    {k : ℕ} (hk : k ≤ L) :
    (w*a^k) * |twoPairRealGap (fun i => projectionCumulant (p i) z k)| ≤
      (k.factorial : ℝ) * (4*Real.exp 1*(1+S)/S)^L *
        (E + 4*w*(2*(1+2*R))^(L+1)*(a*S)^(L+1)) := by
  have h := twoPair_log_coefficient_bound (fun i => projectionCharacteristic (p i) z)
    (fun i => projectionCharacteristic_contDiff _ _) hR hS ha hw hE hL hslit hhalf
    (fun i s _ j hj hj' => (norm_projectionCharacteristic_iteratedDeriv_le _ _ (hp i) j s).trans
      (hmom i j hj hj')) hgap hk
  rw [norm_twoPairLogTaylorCoefficient_eq_cumulant p z hprob k, ← mul_div_assoc] at h
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact ((div_le_iff₀ hfac).1 h).trans_eq (by ring)

theorem projectionCumulant_norm_bound (p z : A → ℝ) (hprob : ∑ a, p a = 1) (hp : ∀ a, 0 ≤ p a)
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : 0 < k)
    (hmom : ∀ j : ℕ, 0 < j → j ≤ k → ∑ a, p a * |z a|^j ≤ R) :
    |projectionCumulant p z k| ≤ (k.factorial : ℝ) * (1+2*R)^k := by
  let f := projectionCharacteristic p z
  have h₀ : f 0 = 1 := projectionCharacteristic_at_zero p z hprob
  have hslit : f 0 ∈ Complex.slitPlane := by rw [h₀]; exact Complex.one_mem_slitPlane
  have hhalf : 1/2 ≤ ‖f 0‖ := by rw [h₀, norm_one]; norm_num
  have h := norm_logTaylorCoefficient_le_exp (projectionCharacteristic_contDiff p z)
    hR hslit hhalf hk (fun j hj hj' =>
      (norm_projectionCharacteristic_iteratedDeriv_le p z hp j 0).trans (hmom j hj hj'))
  rw [projectionLogTaylorCoefficient_eq_cumulant p z hprob k, norm_div, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at h
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact ((div_le_iff₀ hfac).1 h).trans_eq (mul_comm _ _)

end Paper

