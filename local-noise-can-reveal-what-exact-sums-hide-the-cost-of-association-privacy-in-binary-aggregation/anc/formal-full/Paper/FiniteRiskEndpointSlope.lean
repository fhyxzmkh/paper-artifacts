import Paper.FiniteRiskReflection
import Paper.FiniteRiskRounded

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

private theorem scalarMass_zero_eq_binomial {n : ℕ} (g : ℝ) (k : Fin (n+1)) :
    scalarMass n g 0 k = binomialCountMass n ((1-g)/2) k.val := by
  rw [scalarMass_eq_binomial_convolution]
  simp only [Fin.val_zero, Nat.sub_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    binomialCountMass 0 ((1+g)/2) i * binomialCountMass n ((1-g)/2) j)]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _))]
  · simp [binomialCountMass]
  · intro j _ hj
    simp [binomialCountMass, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

private theorem scalarMass_last_eq_binomial {n : ℕ} (g : ℝ) (k : Fin (n+1)) :
    scalarMass n g (Fin.last n) k = binomialCountMass n ((1+g)/2) k.val := by
  rw [scalarMass_eq_binomial_convolution]
  simp only [Fin.val_last, Nat.sub_self]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    binomialCountMass n ((1+g)/2) i * binomialCountMass 0 ((1-g)/2) j)]
  rw [Finset.sum_eq_single_of_mem k.val (Finset.mem_range.2 (Nat.lt_succ_self _))]
  · simp [binomialCountMass]
  · intro j hj hjk
    have hj' : j < k.val := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hjk
    simp [binomialCountMass, Nat.choose_eq_zero_of_lt (Nat.sub_pos_of_lt hj')]

noncomputable def endpointPosterior (n : ℕ) (g : ℝ) : Fin (n+1) → ℝ :=
  posteriorMean (fun r => (ratEndpointPrior n r : ℝ))
    (scalarMass n g) (scalarTarget n) (fun _ => 1/2)

private theorem endpointPosterior_formula {n : ℕ} (hn : 0 < n) {g : ℝ}
    (hg₀ : 0 ≤ g) (hg₁ : g < 1) (k : Fin (n+1)) :
    let a := (1+g)/2
    let b := (1-g)/2
    endpointPosterior n g k =
      a^k.val*b^(n-k.val) / (a^k.val*b^(n-k.val) + b^k.val*a^(n-k.val)) := by
  let a := (1+g)/2
  let b := (1-g)/2
  let u := a^k.val*b^(n-k.val)
  let v := b^k.val*a^(n-k.val)
  let c : ℝ := n.choose k.val
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by
    dsimp only [c]
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hu : 0 < u := mul_pos (pow_pos ha _) (pow_pos hb _)
  have hv : 0 < v := mul_pos (pow_pos hb _) (pow_pos ha _)
  have hM₀ : scalarMass n g 0 k = c*v := by
    rw [scalarMass_zero_eq_binomial]
    have hba : 1 - (1-g)/2 = (1+g)/2 := by ring
    unfold binomialCountMass
    rw [hba]
    dsimp only [c, v, a, b]
    ring
  have hM₁ : scalarMass n g (Fin.last n) k = c*u := by
    rw [scalarMass_last_eq_binomial]
    have hab : 1 - (1+g)/2 = (1-g)/2 := by ring
    unfold binomialCountMass
    rw [hab]
    dsimp only [c, u, a, b]
    ring
  have hPred : predictiveMass (fun r => (ratEndpointPrior n r : ℝ)) (scalarMass n g) k =
      c*(u+v)/2 := by
    rw [predictiveMass, endpointPrior_expectation hn.ne', hM₀, hM₁]
    ring
  have hNum :
      (∑ r, (ratEndpointPrior n r : ℝ) * scalarMass n g r k * scalarTarget n r) = c*u/2 := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp_rw [mul_assoc]
    rw [endpointPrior_expectation hn.ne', hM₀, hM₁]
    simp only [scalarTarget, Fin.val_zero, Nat.cast_zero, zero_div, mul_zero,
      Fin.val_last, div_self hnR, mul_one, zero_add]
  change endpointPosterior n g k = u/(u+v)
  rw [endpointPosterior, posteriorMean, hPred, hNum,
    ite_eq_right (div_ne_zero (mul_ne_zero hc.ne' (add_pos hu hv).ne') (by norm_num))]
  field_simp [hc.ne', (add_pos hu hv).ne']

/-- The posterior mean for the endpoint prior changes by at most the gain when
one additional positive report is observed. -/
theorem endpointPosterior_step {n : ℕ} (hn : 0 < n) {g : ℝ} (hg₀ : 0 ≤ g)
    (hg₁ : g < 1) (k : Fin n) :
    endpointPosterior n g k.succ - endpointPosterior n g k.castSucc ∈ Set.Icc (0 : ℝ) g := by
  let a := (1+g)/2
  let b := (1-g)/2
  let u := a^k.val*b^(n-(k.val+1))
  let v := b^k.val*a^(n-(k.val+1))
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hu : 0 < u := mul_pos (pow_pos ha _) (pow_pos hb _)
  have hv : 0 < v := mul_pos (pow_pos hb _) (pow_pos ha _)
  have hD₀ : 0 < b*u+a*v := add_pos (mul_pos hb hu) (mul_pos ha hv)
  have hD₁ : 0 < a*u+b*v := add_pos (mul_pos ha hu) (mul_pos hb hv)
  have hExp : n-k.val = n-(k.val+1)+1 := by have := k.isLt; omega
  have hU₀ : a^k.val*b^(n-k.val) = b*u := by
    rw [hExp, pow_succ]
    dsimp [u]
    ring
  have hV₀ : b^k.val*a^(n-k.val) = a*v := by
    rw [hExp, pow_succ]
    dsimp [v]
    ring
  have hU₁ : a^(k.val+1)*b^(n-(k.val+1)) = a*u := by
    rw [pow_succ]
    dsimp [u]
    ring
  have hV₁ : b^(k.val+1)*a^(n-(k.val+1)) = b*v := by
    rw [pow_succ]
    dsimp [v]
    ring
  have hP₀ := endpointPosterior_formula hn hg₀ hg₁ k.castSucc
  have hP₁ := endpointPosterior_formula hn hg₀ hg₁ k.succ
  change endpointPosterior n g k.castSucc =
    a^k.val*b^(n-k.val)/(a^k.val*b^(n-k.val)+b^k.val*a^(n-k.val)) at hP₀
  change endpointPosterior n g k.succ =
    a^(k.val+1)*b^(n-(k.val+1))/(a^(k.val+1)*b^(n-(k.val+1))+b^(k.val+1)*a^(n-(k.val+1))) at hP₁
  rw [hU₀, hV₀] at hP₀
  rw [hU₁, hV₁] at hP₁
  have hAB : a^2-b^2 = g := by dsimp [a,b]; ring
  have hDen : u*v ≤ (a*u+b*v)*(b*u+a*v) := by
    have he : (a*u+b*v)*(b*u+a*v) = u*v + a*b*(u-v)^2 := by
      dsimp only [a,b]
      ring
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
  have hDiff : a*u/(a*u+b*v) - b*u/(b*u+a*v) =
      g*(u*v)/((a*u+b*v)*(b*u+a*v)) := by
    rw [← hAB]
    field_simp [hD₀.ne', hD₁.ne']
    ring
  rw [hP₀, hP₁, hDiff]
  exact ⟨div_nonneg (mul_nonneg hg₀ (mul_nonneg hu.le hv.le)) (mul_pos hD₁ hD₀).le,
    (div_le_iff₀ (mul_pos hD₁ hD₀)).2 (mul_le_mul_of_nonneg_left hDen hg₀)⟩

end Paper.ScalarRisk