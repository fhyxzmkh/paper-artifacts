import Paper.FiniteRiskRounded
import Paper.FiniteRiskRational
import Paper.FiniteRiskMassEnclosure

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

namespace Paper.ScalarRisk

/-- Normalize a finite integer prior. -/
def integerPrior {n : ℕ} (w : Fin (n+1) → ℕ) (r : Fin (n+1)) : ℚ :=
  (w r : ℚ) / (∑ i, w i : ℕ)

theorem integerPrior_nonneg {n : ℕ} (w : Fin (n+1) → ℕ) (r : Fin (n+1)) :
    0 ≤ integerPrior w r := by
  unfold integerPrior
  positivity

theorem integerPrior_sum {n : ℕ} (w : Fin (n+1) → ℕ) (hW : 0 < ∑ r, w r) :
    ∑ r, integerPrior w r = 1 := by
  have hw : ((∑ r, w r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
  simp only [integerPrior, ← Finset.sum_div, ← Nat.cast_sum, div_self hw]

def integralPriorPredictive (n a b : ℕ) (w : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℕ :=
  ∑ r, w r * integralCountMass n a b r k

def integralPriorSignal (n a b : ℕ) (w : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℕ :=
  ∑ r, w r * r.val * integralCountMass n a b r k

private theorem integralPriorSignal_le (n a b : ℕ) (w : Fin (n+1) → ℕ) (k : Fin (n+1)) :
    integralPriorSignal n a b w k ≤ n * integralPriorPredictive n a b w k := by
  unfold integralPriorSignal integralPriorPredictive
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [mul_left_comm n, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ r.isLt))

/-- The actual posterior mean in the count experiment, expressed as a ratio of integer
prior-weighted convolutions. -/
private theorem posteriorMean_eq_integerPriorSignal {n a b : ℕ} (hn : 0 < n) (hab : a + b ≠ 0)
    (w : Fin (n+1) → ℕ) (hW : 0 < ∑ r, w r) (k : Fin (n+1))
    (hZ : 0 < integralPriorPredictive n a b w k) :
    posteriorMean (fun r => (integerPrior w r : ℝ))
      (scalarMass n (((a : ℝ)-b)/(a+b : ℕ))) (scalarTarget n) (fun _ => 1/2) k =
      (integralPriorSignal n a b w k : ℝ) / ((n : ℝ) * integralPriorPredictive n a b w k) := by
  let p r := (integerPrior w r : ℝ)
  let m := scalarMass n (((a : ℝ)-b)/(a+b : ℕ))
  let D : ℝ := ((a+b : ℕ) : ℝ)^n
  let W : ℝ := (∑ r, w r : ℕ)
  let Z : ℝ := integralPriorPredictive n a b w k
  let U : ℝ := integralPriorSignal n a b w k
  have hD : D ≠ 0 := by
    have h : ((a+b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab
    exact pow_ne_zero _ h
  have hW' : W ≠ 0 := by
    dsimp only [W]
    exact_mod_cast hW.ne'
  have hZ' : Z ≠ 0 := by
    dsimp only [Z]
    exact_mod_cast hZ.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hP (r : Fin (n+1)) : p r = (w r : ℝ)/W := by
    simp [p, integerPrior, W]
  have hM (r : Fin (n+1)) : m r k = (integralCountMass n a b r k : ℝ)/D :=
    scalarMass_eq_integralCountMass n a b hab r k
  have hPred : predictiveMass p m k = Z / (W*D) := by
    unfold predictiveMass Z integralPriorPredictive
    simp_rw [hP, hM, div_mul_div_comm, ← Finset.sum_div, Nat.cast_sum, Nat.cast_mul]
  have hNum : (∑ r, p r * m r k * scalarTarget n r) = U / (W*D*n) := by
    unfold U integralPriorSignal
    simp_rw [hP, hM, scalarTarget, div_mul_div_comm, ← Finset.sum_div, Nat.cast_sum, Nat.cast_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  change posteriorMean p m (scalarTarget n) _ k = U / ((n : ℝ) * Z)
  rw [posteriorMean, hPred, ite_eq_right (div_ne_zero hZ' (mul_ne_zero hW' hD)), hNum]
  field_simp

/-- Grid posterior for an arbitrary normalized integer prior. -/
def integralWeightedRule (n a b s : ℕ) (w : Fin (n+1) → ℕ) (k : Fin (n+1)) : ℕ :=
  s * integralPriorSignal n a b w k / (n * integralPriorPredictive n a b w k)

private theorem integralWeightedRule_error {n a b s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (w : Fin (n+1) → ℕ) (k : Fin (n+1)) (hP : 0 < integralPriorPredictive n a b w k) :
    let U := (integralPriorSignal n a b w k : ℝ)
    let Z := ((n * integralPriorPredictive n a b w k : ℕ) : ℝ)
    let c := (integralWeightedRule n a b s w k : ℝ) / s
    c ∈ Set.Icc (0 : ℝ) 1 ∧ |c - U / Z| ≤ 1 / s := by
  dsimp only
  let u := integralPriorSignal n a b w k
  let z := n * integralPriorPredictive n a b w k
  let q := integralWeightedRule n a b s w k
  change (q : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) / s - (u : ℝ) / z| ≤ 1 / s
  have hz₀ : 0 < z := Nat.mul_pos hn hP
  have hz : 0 < (z : ℝ) := by exact_mod_cast hz₀
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have huz : (u : ℝ) ≤ z := by exact_mod_cast integralPriorSignal_le n a b w k
  have heq : (z : ℝ) * q + ((s * u) % z : ℕ) = (s : ℝ) * u := by
    exact_mod_cast (Nat.div_add_mod (s*u) z)
  have hRem : (((s*u) % z : ℕ) : ℝ) < z := by exact_mod_cast Nat.mod_lt (s*u) hz₀
  have hRem₀ : 0 ≤ (((s*u) % z : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLo : (q : ℝ) / s ≤ (u : ℝ) / z := by
    apply (div_le_div_iff₀ hs' hz).2
    nlinarith only [heq, hRem₀]
  have hHi : (u : ℝ) / z ≤ (q : ℝ) / s + 1 / s := by
    rw [← add_div]
    apply (div_le_div_iff₀ hz hs').2
    nlinarith only [heq, hRem]
  refine ⟨⟨by positivity, hLo.trans ((div_le_one hz).2 huz)⟩, abs_sub_le_iff.mpr ?_⟩
  constructor <;> linarith only [hLo, hHi, show 0 ≤ (1 : ℝ)/s by positivity]

/-- Integer numerator for the risk of the rounded weighted-prior posterior. -/
def integralWeightedRisk (n a b s : ℕ) (w : Fin (n+1) → ℕ) (r : Fin (n+1)) : ℤ :=
  (List.ofFn fun k : Fin (n+1) => (integralCountMass n a b r k : ℤ) *
    ((n : ℤ) * integralWeightedRule n a b s w k - (s : ℤ) * r.val)^2).sum

private theorem integralWeightedRisk_eq {n a b s : ℕ} (hn : 0 < n) (hab : a + b ≠ 0)
    (hs : 0 < s) (w : Fin (n+1) → ℕ) (r : Fin (n+1)) :
    squaredError (scalarMass n (((a : ℝ)-b)/(a+b : ℕ))) (scalarTarget n)
      (fun k => (integralWeightedRule n a b s w k : ℝ)/s) r =
      (integralWeightedRisk n a b s w r : ℝ) / (((a+b : ℕ) : ℝ)^n * ((n : ℝ)*s)^2) := by
  have hD : ((a+b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [squaredError, integralWeightedRisk, List.sum_ofFn, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [scalarMass_eq_integralCountMass n a b hab, scalarTarget]
  push_cast
  field_simp

/-- Integer tests, with a rigorous two-grid-mesh risk allowance, certify both rational
reference risks for any finite integer prior. -/
theorem ratWeightedRisk_bounds_of_integer_tests_on {n a b s al bl den : ℕ} (P : Fin (n+1) → Prop)
    (hn : 0 < n) (hab : a+b ≠ 0) (hs : 0 < s) (w : Fin (n+1) → ℕ)
    (hW : 0 < ∑ r, w r) (hP : ∀ k, 0 < integralPriorPredictive n a b w k)
    {g A B : ℚ} (hG : (g : ℝ) = ((a : ℝ)-b)/(a+b : ℕ)) (hg : (g : ℝ) ∈ Set.Icc 0 1)
    (hDen : 0 < den)
    (hLower : (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (al : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))
    (hUpper : ∀ r, P r → integralWeightedRisk n a b s w r * den ≤
      (bl : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))
    (hA : (A : ℝ) ≤ (al : ℝ)/den - 2/s) (hB : (bl : ℝ)/den + 2/s ≤ (B : ℝ)) :
    A ≤ ratScalarPosteriorBayesRisk n (integerPrior w) g ∧
      ∀ r, P r → ratScalarPosteriorRisk n (integerPrior w) g r ≤ B := by
  let m := scalarMass n (g : ℝ)
  let p r := (integerPrior w r : ℝ)
  let d := posteriorMean p m (scalarTarget n) (fun _ => 1/2)
  let c k := (integralWeightedRule n a b s w k : ℝ)/s
  let D : ℝ := ((a+b : ℕ) : ℝ)^n * ((n : ℝ)*s)^2
  let W : ℝ := (∑ r, w r : ℕ)
  have hDen' : 0 < (den : ℝ) := by exact_mod_cast hDen
  have hW' : 0 < W := by dsimp only [W]; exact_mod_cast hW
  have hD : 0 < D := by
    have ha : 0 < ((a+b : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hab
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    positivity
  have hp r : p r = (w r : ℝ)/W := by simp [p, integerPrior, W]
  have hp₀ r : 0 ≤ p r := Rat.cast_nonneg.mpr (integerPrior_nonneg w r)
  have hpSum : ∑ r, p r = 1 := by
    simp only [p, ← Rat.cast_sum, integerPrior_sum w hW, Rat.cast_one]
  have hMass₀ (r k : Fin (n+1)) : 0 ≤ m r k := countMass_nonneg hg (representative r) k
  have hdc k : |c k - d k| ≤ 1 / (s : ℝ) := by
    dsimp only [d, m, p, c]
    rw [hG, posteriorMean_eq_integerPriorSignal hn hab w hW k (hP k)]
    simpa only [Nat.cast_mul] using (integralWeightedRule_error hn hs w k (hP k)).2
  have hc k : c k ∈ Set.Icc (0 : ℝ) 1 := (integralWeightedRule_error hn hs w k (hP k)).1
  have hd k : d k ∈ Set.Icc (0 : ℝ) 1 :=
    posteriorMean_mem_unitInterval hp₀ hMass₀ scalarTarget_mem (fun _ => ⟨by norm_num, by norm_num⟩) k
  have hLoss (r k : Fin (n+1)) :
      |(c k - scalarTarget n r)^2 - (d k - scalarTarget n r)^2| ≤ 2 / (s : ℝ) := by
    have hT := scalarTarget_mem r
    have hsum : |c k + d k - 2 * scalarTarget n r| ≤ 2 := abs_le.mpr
      ⟨by linarith [(hc k).1,(hd k).1,hT.2], by linarith [(hc k).2,(hd k).2,hT.1]⟩
    have he :
        (c k - scalarTarget n r)^2 - (d k - scalarTarget n r)^2 =
          (c k - d k) * (c k + d k - 2 * scalarTarget n r) := by ring
    rw [he, abs_mul]
    simpa only [div_eq_mul_inv, one_mul, mul_comm ((s : ℝ)⁻¹) 2] using
      mul_le_mul (hdc k) hsum (abs_nonneg _) (by positivity)
  have hDiff r :
      |squaredError m (scalarTarget n) c r - squaredError m (scalarTarget n) d r| ≤ 2 / (s : ℝ) := by
    unfold squaredError
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul, abs_of_nonneg (hMass₀ _ _)]
    calc
      _ ≤ ∑ k, m r k * (2 / (s : ℝ)) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hLoss r k) (hMass₀ r k)
      _ = _ := by rw [← Finset.sum_mul, show ∑ k, m r k = 1 from countMass_sum _ _, one_mul]
  have hExact r : squaredError m (scalarTarget n) c r = (integralWeightedRisk n a b s w r : ℝ)/D := by
    unfold m c
    rw [hG]
    exact integralWeightedRisk_eq hn hab hs w r
  have hPriorExact :
      priorError p m (scalarTarget n) c =
        (∑ r, (w r : ℝ) * (integralWeightedRisk n a b s w r : ℝ)) / (W*D) := by
    unfold priorError
    simp_rw [hp, hExact, div_mul_div_comm, ← Finset.sum_div]
  constructor
  · refine (Rat.cast_le (K := ℝ)).mp ?_
    rw [cast_ratScalarPosteriorBayesRisk]
    change (A : ℝ) ≤ priorError p m (scalarTarget n) d
    have h1 : (al : ℝ)/den ≤ priorError p m (scalarTarget n) c := by
      rw [hPriorExact, div_le_div_iff₀ hDen' (mul_pos hW' hD)]
      have hc : (∑ r, (w r : ℝ) * (integralWeightedRisk n a b s w r : ℝ)) * den ≥
          (al : ℝ) * W * D := by
        unfold W D
        exact_mod_cast hLower
      nlinarith only [hc]
    have h2 : priorError p m (scalarTarget n) c ≤ priorError p m (scalarTarget n) d + 2/s := by
      calc
        _ ≤ ∑ r, p r * (squaredError m (scalarTarget n) d r + 2 / (s : ℝ)) := by
          apply Finset.sum_le_sum
          intro r _
          apply mul_le_mul_of_nonneg_left _ (hp₀ r)
          linarith only [(abs_sub_le_iff.mp (hDiff r)).1]
        _ = _ := by simp only [priorError, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpSum, one_mul]
    linarith only [hA,h1,h2]
  · intro r hr
    refine (Rat.cast_le (K := ℝ)).mp ?_
    rw [cast_ratScalarPosteriorRisk]
    change squaredError m (scalarTarget n) d r ≤ (B : ℝ)
    have h1 : squaredError m (scalarTarget n) c r ≤ (bl : ℝ)/den := by
      rw [hExact, div_le_div_iff₀ hD hDen']
      unfold D
      exact_mod_cast hUpper r hr
    have h2 := (abs_sub_le_iff.mp (hDiff r)).2
    linarith only [hB,h1,h2]


theorem ratWeightedRisk_bounds_of_integer_tests {n a b s al bl den : ℕ}
    (hn : 0 < n) (hab : a+b ≠ 0) (hs : 0 < s) (w : Fin (n+1) → ℕ)
    (hW : 0 < ∑ r, w r) (hP : ∀ k, 0 < integralPriorPredictive n a b w k)
    {g A B : ℚ} (hG : (g : ℝ) = ((a : ℝ)-b)/(a+b : ℕ)) (hg : (g : ℝ) ∈ Set.Icc 0 1)
    (hDen : 0 < den)
    (hLower : (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (al : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))
    (hUpper : ∀ r, integralWeightedRisk n a b s w r * den ≤
      (bl : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))
    (hA : (A : ℝ) ≤ (al : ℝ)/den - 2/s) (hB : (bl : ℝ)/den + 2/s ≤ (B : ℝ)) :
    A ≤ ratScalarPosteriorBayesRisk n (integerPrior w) g ∧
      ∀ r, ratScalarPosteriorRisk n (integerPrior w) g r ≤ B := by
  obtain ⟨hL,hU⟩ := ratWeightedRisk_bounds_of_integer_tests_on (fun _ => True)
    hn hab hs w hW hP hG hg hDen hLower (fun r _ => hUpper r) hA hB
  exact ⟨hL, fun r => hU r trivial⟩
end Paper.ScalarRisk


