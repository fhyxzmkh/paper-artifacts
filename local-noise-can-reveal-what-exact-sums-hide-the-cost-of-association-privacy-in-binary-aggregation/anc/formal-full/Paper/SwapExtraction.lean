import Paper.SwapTaylorBounds
import Paper.SwapInterpolation

set_option autoImplicit false

namespace Paper

open scoped BigOperators Polynomial
open Polynomial Set

def twoPairGap (u : Fin 4 → ℂ) : ℂ := u 0 + u 1 - (u 2 + u 3)

theorem norm_twoPairGap_sub_le (u v : Fin 4 → ℂ) :
    ‖twoPairGap u-twoPairGap v‖ ≤
      ‖u 0-v 0‖+‖u 1-v 1‖+‖u 2-v 2‖+‖u 3-v 3‖ := by
  rw [show twoPairGap u-twoPairGap v = ((u 0-v 0)+(u 1-v 1))-((u 2-v 2)+(u 3-v 3)) by
    unfold twoPairGap
    ring]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq
    (add_assoc _ _ _).symm)

noncomputable def finiteSeriesPolynomial (a : ℕ → ℂ) (L : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (L+1), monomial k (a k)

@[simp] theorem finiteSeriesPolynomial_coeff (a : ℕ → ℂ) (L k : ℕ) :
    (finiteSeriesPolynomial a L).coeff k = if k ≤ L then a k else 0 := by
  unfold finiteSeriesPolynomial
  change (lcoeff ℂ k) (∑ j ∈ Finset.range (L+1), monomial j (a j)) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem finiteSeriesPolynomial_natDegree_le (a : ℕ → ℂ) (L : ℕ) :
    (finiteSeriesPolynomial a L).natDegree ≤ L := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [not_le.mpr hk]

@[simp] theorem finiteSeriesPolynomial_eval (a : ℕ → ℂ) (L : ℕ) (z : ℂ) :
    (finiteSeriesPolynomial a L).eval z = ∑ k ∈ Finset.range (L+1), a k * z^k := by
  unfold finiteSeriesPolynomial
  change (evalRingHom z) (∑ k ∈ Finset.range (L+1), monomial k (a k)) = _
  rw [map_sum]
  simp only [coe_evalRingHom, eval_monomial]

/-- Taylor expansion and grid interpolation applied to a sum of two logs minus
a second sum of two logs. The same estimate allows any finite expansion order. -/
theorem twoPair_log_coefficient_bound (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f i))
    {R S a w E : ℝ} (hR : 0 ≤ R) (hS : 0 < S) (ha : 0 < a)
    (hw : 0 ≤ w) (hE : 0 ≤ E) {L : ℕ} (hL : 0 < L)
    (hslit : ∀ i, ∀ s ∈ Icc 0 (a*S), f i s ∈ Complex.slitPlane)
    (hhalf : ∀ i, ∀ s ∈ Icc 0 (a*S), 1/2 ≤ ‖f i s‖)
    (hder : ∀ i, ∀ s ∈ Icc 0 (a*S), ∀ j : ℕ, 0 < j → j ≤ L+1 → ‖iteratedDeriv j (f i) s‖ ≤ R)
    (hgap : ∀ s ∈ Icc 0 S, ‖(w : ℂ) * twoPairGap (fun i => Complex.log (f i (a*s)))‖ ≤ E)
    {k : ℕ} (hk : k ≤ L) :
    (w*a^k) * ‖twoPairGap (fun i => logTaylorCoefficient (f i) k 0)‖ ≤
      (4*Real.exp 1*(1+S)/S)^L * (E + 4*w*(2*(1+2*R))^(L+1)*(a*S)^(L+1)) := by
  let c := 2*(1+2*R)
  let A (k : ℕ) := (w : ℂ)*(a : ℂ)^k*twoPairGap (fun i => logTaylorCoefficient (f i) k 0)
  let p := finiteSeriesPolynomial A L
  let U (s : ℝ) (i : Fin 4) :=
    ∑ k ∈ Finset.range (L+1), logTaylorCoefficient (f i) k 0 * ((a*s : ℝ) : ℂ)^k
  let V (s : ℝ) (i : Fin 4) := Complex.log (f i (a*s))
  have hc : 0 ≤ c := by unfold c; positivity
  have hep (s : ℝ) : p.eval (s : ℂ) = (w : ℂ) * twoPairGap (U s) := by
    change (finiteSeriesPolynomial A L).eval (s : ℂ) = _
    rw [finiteSeriesPolynomial_eval]
    unfold twoPairGap U
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [A, twoPairGap, Complex.ofReal_mul, mul_pow]
    ring
  have hB (s : ℝ) (hs : s ∈ Icc 0 S) :
      ‖p.eval (s : ℂ)‖ ≤ E + 4*w*c^(L+1)*(a*S)^(L+1) := by
    have hsa : a*s ∈ Icc 0 (a*S) :=
      ⟨mul_nonneg ha.le hs.1, mul_le_mul_of_nonneg_left hs.2 ha.le⟩
    have hr (i : Fin 4) : ‖V s i - U s i‖ ≤ c^(L+1)*(a*S)^(L+1) :=
      (complexLog_taylor_remainder (hf i) hR (mul_pos ha hS) hsa L
        (hslit i) (hhalf i) (hder i)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsa.1 hsa.2 _) (by positivity))
    have hGap : ‖twoPairGap (U s)-twoPairGap (V s)‖ ≤ 4*(c^(L+1)*(a*S)^(L+1)) := by
      rw [norm_sub_rev]
      exact (norm_twoPairGap_sub_le (V s) (U s)).trans (by linarith [hr 0, hr 1, hr 2, hr 3])
    have hdiff : ‖(w : ℂ)*twoPairGap (U s)-(w : ℂ)*twoPairGap (V s)‖ ≤
        4*w*c^(L+1)*(a*S)^(L+1) := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left hGap hw).trans_eq (by ring)
    rw [hep]
    rw [norm_sub_rev] at hdiff
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hgap s hs) hdiff)
  have hn (i : ℕ) (hi : i ≤ L) : ‖p.eval (equallySpacedNode S L i)‖ ≤
      E + 4*w*c^(L+1)*(a*S)^(L+1) := hB _ (equallySpacedNode_real_mem hS hL hi)
  have hcoeff := equallySpaced_coeff_le_of_eval_le hS hL p
    (finiteSeriesPolynomial_natDegree_le _ _) (by positivity) hn k
  change ‖(finiteSeriesPolynomial A L).coeff k‖ ≤ _ at hcoeff
  rw [finiteSeriesPolynomial_coeff, ite_eq_left hk] at hcoeff
  unfold A at hcoeff
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hw, abs_of_pos ha] at hcoeff
  exact hcoeff

end Paper

