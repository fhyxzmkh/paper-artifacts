import Paper.FiniteRiskInteger
import Paper.FiniteRiskMassEnclosure

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper.ScalarRisk

theorem endpointPrior_expectation {n : ℕ} (hn : n ≠ 0) (F : Fin (n + 1) → ℝ) :
    (∑ r, (ratEndpointPrior n r : ℝ) * F r) = (F 0 + F (Fin.last n)) / 2 := by
  have hneq : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    exact hn (congrArg Fin.val h).symm
  have hterm (r : Fin (n + 1)) : (ratEndpointPrior n r : ℝ) * F r =
      (if r = 0 then F 0 / 2 else 0) + (if r = Fin.last n then F (Fin.last n) / 2 else 0) := by
    by_cases h₀ : r = 0 <;> by_cases h₁ : r = Fin.last n
    · exact (hneq (h₀.symm.trans h₁)).elim
    · simp [ratEndpointPrior, h₀, hn]
      ring
    · simp [ratEndpointPrior, h₁, hn]
      ring
    · simp [ratEndpointPrior, h₀, h₁]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

def integralEndpointSum (n a b : ℕ) (k : Fin (n + 1)) : ℕ :=
  integralCountMass n a b 0 k + integralCountMass n a b (Fin.last n) k

private theorem endpointPosterior_eq_integral_div {n a b : ℕ}
    (hn : n ≠ 0) (hab : a + b ≠ 0) (k : Fin (n + 1)) (hZ : 0 < integralEndpointSum n a b k) :
    posteriorMean (fun r => (ratEndpointPrior n r : ℝ))
      (scalarMass n (((a : ℝ) - b) / (a + b : ℕ))) (scalarTarget n) (fun _ => 1 / 2) k =
      (integralCountMass n a b (Fin.last n) k : ℝ) / integralEndpointSum n a b k := by
  let m := scalarMass n (((a : ℝ) - b) / (a + b : ℕ))
  let D : ℝ := (a + b : ℕ)
  have hD : D ≠ 0 := by dsimp only [D]; exact_mod_cast hab
  have hDen : (integralEndpointSum n a b k : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hMass (r : Fin (n + 1)) : m r k = (integralCountMass n a b r k : ℝ) / D^n :=
    scalarMass_eq_integralCountMass n a b hab r k
  have hPred : predictiveMass (fun r => (ratEndpointPrior n r : ℝ)) m k =
      (integralEndpointSum n a b k : ℝ) / (2 * D ^ n) := by
    unfold predictiveMass
    rw [endpointPrior_expectation hn, hMass, hMass]
    unfold integralEndpointSum
    push_cast
    ring
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  change posteriorMean (fun r => (ratEndpointPrior n r : ℝ)) m (scalarTarget n)
    (fun _ => 1 / 2) k = _
  rw [posteriorMean, hPred, ite_eq_right (div_ne_zero hDen (mul_ne_zero (by norm_num) (pow_ne_zero _ hD)))]
  simp_rw [mul_assoc]
  rw [endpointPrior_expectation hn]
  simp only [scalarTarget, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_div, mul_zero,
    div_self hnR, mul_one, zero_add]
  rw [hMass]
  field_simp

/-- Posterior mean rounded down on a uniform integer grid. -/
def integralEndpointRule (n a b s : ℕ) (k : Fin (n + 1)) : ℕ :=
  s * integralCountMass n a b (Fin.last n) k / integralEndpointSum n a b k

/-- Integer numerator of the risk of the grid rule, at a given true count. -/
def integralEndpointRisk (n a b s : ℕ) (r : Fin (n + 1)) : ℤ :=
  (List.ofFn fun k : Fin (n + 1) => (integralCountMass n a b r k : ℤ) *
    ((n : ℤ) * integralEndpointRule n a b s k - (s : ℤ) * r.val)^2).sum

private theorem integralEndpointRisk_nonneg (n a b s : ℕ) (r : Fin (n + 1)) :
    0 ≤ integralEndpointRisk n a b s r := by
  rw [integralEndpointRisk, List.sum_ofFn]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)

private theorem integralEndpointRule_error {n a b s : ℕ} (hs : 0 < s) (k : Fin (n + 1))
    (hZ : 0 < integralEndpointSum n a b k) :
    let W := (integralCountMass n a b (Fin.last n) k : ℝ)
    let Z := (integralEndpointSum n a b k : ℝ)
    let c := (integralEndpointRule n a b s k : ℝ) / s
    c ∈ Set.Icc (0 : ℝ) 1 ∧ |c - W / Z| ≤ 1 / s := by
  dsimp only
  let w := integralCountMass n a b (Fin.last n) k
  let z := integralEndpointSum n a b k
  let q := integralEndpointRule n a b s k
  change (q : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) / s - (w : ℝ) / z| ≤ 1 / s
  have hz : 0 < (z : ℝ) := by exact_mod_cast hZ
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hwz : (w : ℝ) ≤ z := by exact_mod_cast (Nat.le_add_left w (integralCountMass n a b 0 k))
  have heq : (z : ℝ) * q + ((s * w) % z : ℕ) = (s : ℝ) * w := by
    exact_mod_cast (Nat.div_add_mod (s * w) z)
  have hRem : (((s * w) % z : ℕ) : ℝ) < z := by exact_mod_cast Nat.mod_lt (s * w) hZ
  have hRem₀ : 0 ≤ (((s * w) % z : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLo : (q : ℝ) / s ≤ (w : ℝ) / z := by
    apply (div_le_div_iff₀ hsR hz).2
    nlinarith only [heq, hRem₀]
  have hHi : (w : ℝ) / z ≤ (q : ℝ) / s + 1 / s := by
    rw [← add_div]
    apply (div_le_div_iff₀ hz hsR).2
    nlinarith only [heq, hRem]
  refine ⟨⟨by positivity, hLo.trans ((div_le_one hz).2 hwz)⟩, abs_sub_le_iff.mpr ?_⟩
  constructor <;> linarith only [hLo, hHi, show 0 ≤ (1 : ℝ) / s by positivity]

private theorem integralEndpointRisk_eq {n a b s : ℕ} (hn : 0 < n) (hab : a + b ≠ 0)
    (hs : 0 < s) (r : Fin (n + 1)) :
    squaredError (scalarMass n (((a : ℝ) - b) / (a + b : ℕ))) (scalarTarget n)
      (fun k => (integralEndpointRule n a b s k : ℝ) / s) r =
      (integralEndpointRisk n a b s r : ℝ) /
        (((a + b : ℕ) : ℝ) ^ n * ((n : ℝ) * s)^2) := by
  have hD : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [squaredError, integralEndpointRisk, List.sum_ofFn, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [scalarMass_eq_integralCountMass n a b hab, scalarTarget]
  push_cast
  field_simp

/-- A pair of integer tests certifies rational Bayes and worst risks. The only approximation
is a deterministic grid rounding whose effect on every row is at most twice the mesh. -/
theorem ratEndpointRisk_bounds_of_integer_tests_on {n a b s : ℕ} (P : Fin (n+1) → Prop) (hn : 0 < n) (hab : a + b ≠ 0)
    (hs : 0 < s) (hZ : ∀ k, 0 < integralEndpointSum n a b k)
    {g A B : ℚ} (hG : (g : ℝ) = ((a : ℝ) - b) / (a + b : ℕ))
    (hg : (g : ℝ) ∈ Set.Icc 0 1)
    {al bl den : ℕ} (hDen : 0 < den)
    (hLower : ((integralEndpointRisk n a b s 0 + integralEndpointRisk n a b s (Fin.last n)) * den)
      ≥ 2 * (al : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ) * s)^2))
    (hUpper : ∀ r, P r → integralEndpointRisk n a b s r * den ≤
      (bl : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ) * s)^2))
    (hA : (A : ℝ) ≤ (al : ℝ) / den - 2 / s)
    (hB : (bl : ℝ) / den + 2 / s ≤ (B : ℝ)) :
    A ≤ ratScalarPosteriorBayesRisk n (ratEndpointPrior n) g ∧
      ∀ r, P r → ratScalarPosteriorRisk n (ratEndpointPrior n) g r ≤ B := by
  let m := scalarMass n (g : ℝ)
  let d := posteriorMean (fun r => (ratEndpointPrior n r : ℝ)) m (scalarTarget n) (fun _ => 1 / 2)
  let c : Fin (n + 1) → ℝ := fun k => (integralEndpointRule n a b s k : ℝ) / s
  have hMass₀ (r k : Fin (n + 1)) : 0 ≤ m r k := countMass_nonneg hg (representative r) k
  have hmd k : |c k - d k| ≤ 1 / (s : ℝ) := by
    unfold d m
    rw [hG, endpointPosterior_eq_integral_div hn.ne' hab k (hZ k)]
    exact (integralEndpointRule_error hs k (hZ k)).2
  have hc k : c k ∈ Set.Icc (0 : ℝ) 1 := (integralEndpointRule_error hs k (hZ k)).1
  have hd k : d k ∈ Set.Icc (0 : ℝ) 1 :=
    posteriorMean_mem_unitInterval (fun r => Rat.cast_nonneg.mpr (ratEndpointPrior_nonneg _ r))
      hMass₀ scalarTarget_mem (fun _ => ⟨by norm_num, by norm_num⟩) k
  have hLoss (r k : Fin (n + 1)) :
      |(c k - scalarTarget n r)^2 - (d k - scalarTarget n r)^2| ≤ 2 / (s : ℝ) := by
    have hT := scalarTarget_mem r
    have hsum : |c k + d k - 2 * scalarTarget n r| ≤ 2 := abs_le.mpr
      ⟨by linarith [(hc k).1, (hd k).1, hT.2], by linarith [(hc k).2, (hd k).2, hT.1]⟩
    have ht : (c k - scalarTarget n r)^2 - (d k - scalarTarget n r)^2 =
        (c k - d k) * (c k + d k - 2 * scalarTarget n r) := by ring
    rw [ht, abs_mul]
    simpa only [div_eq_mul_inv, one_mul, mul_comm ((s : ℝ)⁻¹) 2] using
      mul_le_mul (hmd k) hsum (abs_nonneg _) (by positivity)
  have hRisk (r : Fin (n + 1)) :
      |squaredError m (scalarTarget n) c r - squaredError m (scalarTarget n) d r| ≤ 2 / (s : ℝ) := by
    unfold squaredError
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul, abs_of_nonneg (hMass₀ _ _)]
    calc
      _ ≤ ∑ k, m r k * (2 / (s : ℝ)) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hLoss r k) (hMass₀ r k)
      _ = _ := by rw [← Finset.sum_mul, show ∑ k, m r k = 1 from countMass_sum _ _, one_mul]
  let v := fun r => (integralEndpointRisk n a b s r : ℝ)
  let D : ℝ := ((a + b : ℕ) : ℝ)^n * ((n : ℝ) * s)^2
  have hD : 0 < D := by
    have ha : 0 < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hab
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    positivity
  have hRiskExact r : squaredError m (scalarTarget n) c r = v r / D := by
    unfold m c
    rw [hG]
    exact integralEndpointRisk_eq hn hab hs r
  constructor
  · refine (Rat.cast_le (K := ℝ)).mp ?_
    rw [cast_ratScalarPosteriorBayesRisk]
    change _ ≤ priorError (fun r => (ratEndpointPrior n r : ℝ)) m (scalarTarget n) d
    rw [priorError, endpointPrior_expectation hn.ne']
    have hlow : (al : ℝ) / den ≤ (v 0 / D + v (Fin.last n) / D) / 2 := by
      have hden : 0 < (den : ℝ) := by exact_mod_cast hDen
      have hcast : (v 0 + v (Fin.last n)) * (den : ℝ) ≥ 2 * (al : ℝ) * D := by
        unfold v D
        exact_mod_cast hLower
      have heq : (v 0 / D + v (Fin.last n) / D) / 2 = (v 0 + v (Fin.last n)) / (D * 2) := by
        field_simp
      rw [heq, div_le_div_iff₀ hden (mul_pos hD (by norm_num))]
      nlinarith only [hcast]
    have hz₀ := (abs_sub_le_iff.mp (hRisk 0)).1
    have hz₁ := (abs_sub_le_iff.mp (hRisk (Fin.last n))).1
    rw [hRiskExact] at hz₀ hz₁
    linarith only [hA, hlow, hz₀, hz₁]
  · intro r hr
    refine (Rat.cast_le (K := ℝ)).mp ?_
    rw [cast_ratScalarPosteriorRisk]
    change squaredError m (scalarTarget n) d r ≤ _
    have hden : 0 < (den : ℝ) := by exact_mod_cast hDen
    have hcast : v r * (den : ℝ) ≤ (bl : ℝ) * D := by
      unfold v D
      exact_mod_cast hUpper r hr
    have hu' : v r / D ≤ (bl : ℝ) / den :=
      (div_le_div_iff₀ hD hden).2 hcast
    have hdist := (abs_sub_le_iff.mp (hRisk r)).2
    rw [hRiskExact] at hdist
    linarith only [hB, hu', hdist]


theorem ratEndpointRisk_bounds_of_integer_tests {n a b s : ℕ} (hn : 0 < n) (hab : a + b ≠ 0)
    (hs : 0 < s) (hZ : ∀ k, 0 < integralEndpointSum n a b k)
    {g A B : ℚ} (hG : (g : ℝ) = ((a : ℝ) - b) / (a + b : ℕ))
    (hg : (g : ℝ) ∈ Set.Icc 0 1)
    {al bl den : ℕ} (hDen : 0 < den)
    (hLower : ((integralEndpointRisk n a b s 0 + integralEndpointRisk n a b s (Fin.last n)) * den)
      ≥ 2 * (al : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ) * s)^2))
    (hUpper : ∀ r, integralEndpointRisk n a b s r * den ≤
      (bl : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ) * s)^2))
    (hA : (A : ℝ) ≤ (al : ℝ) / den - 2 / s)
    (hB : (bl : ℝ) / den + 2 / s ≤ (B : ℝ)) :
    A ≤ ratScalarPosteriorBayesRisk n (ratEndpointPrior n) g ∧
      ∀ r, ratScalarPosteriorRisk n (ratEndpointPrior n) g r ≤ B := by
  obtain ⟨hL,hU⟩ := ratEndpointRisk_bounds_of_integer_tests_on (fun _ => True)
    hn hab hs hZ hG hg hDen hLower (fun r _ => hUpper r) hA hB
  exact ⟨hL, fun r => hU r trivial⟩
end Paper.ScalarRisk


