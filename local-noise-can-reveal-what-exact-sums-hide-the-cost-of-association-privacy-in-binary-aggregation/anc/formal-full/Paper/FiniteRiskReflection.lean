import Paper.FiniteRiskRational

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Paper.ScalarRisk

private def complementBits (n : ℕ) : Equiv.Perm (Bits n) where
  toFun x := fun i => !(x i)
  invFun x := fun i => !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem bitCount_complement {n : ℕ} (x : Bits n) :
    bitCount (complementBits n x) = (bitCount x).rev := by
  apply Fin.ext
  have hF : (Finset.univ.filter fun i : Fin n => (!(x i)) = true) =
      (Finset.univ.filter fun i : Fin n => x i = true)ᶜ := by
    ext i
    cases hxi : x i <;> simp [hxi]
  change (Finset.univ.filter fun i : Fin n => (!(x i)) = true).card = _
  rw [hF, Finset.card_compl, Fintype.card_fin]
  simp only [Fin.val_rev]
  change n - ((Finset.univ.filter fun i : Fin n => x i = true).card) = (n + 1) - (((Finset.univ.filter fun i : Fin n => x i = true).card) + 1)
  omega

private theorem bitWeight_complement {n : ℕ} (g : ℝ) (x y : Bits n) :
    bitWeight g (complementBits n x) y = bitWeight g x (complementBits n y) := by
  unfold bitWeight
  apply Finset.prod_congr rfl
  intro i _
  change transition g (!(x i)) (y i) = transition g (x i) (!(y i))
  cases x i <;> cases y i <;> simp [transition]

theorem countMass_complement {n : ℕ} (g : ℝ) (x : Bits n) (k : Fin (n+1)) :
    countMass g (complementBits n x) k.rev = countMass g x k := by
  unfold countMass
  refine Fintype.sum_equiv (complementBits n) _ _ fun y => ?_
  rw [bitWeight_complement, bitCount_complement]
  have he : bitCount y = k.rev ↔ (bitCount y).rev = k := by
    constructor
    · intro h
      rw [h, Fin.rev_rev]
    · intro h
      calc
        bitCount y = ((bitCount y).rev).rev := (Fin.rev_rev _).symm
        _ = _ := congrArg Fin.rev h
  simp only [he]

/-- Raw and report counts reflect simultaneously when every bit is complemented. -/
theorem scalarMass_reflect {n : ℕ} (g : ℝ) (r k : Fin (n+1)) :
    scalarMass n g r.rev k.rev = scalarMass n g r k := by
  unfold scalarMass
  have h : bitCount (representative r.rev) = bitCount (complementBits n (representative r)) := by
    rw [bitCount_complement, bitCount_representative, bitCount_representative]
  rw [countMass_of_count_eq g h, countMass_complement]

theorem scalarTarget_reflect {n : ℕ} (hn : 0 < n) (r : Fin (n+1)) :
    scalarTarget n r.rev = 1 - scalarTarget n r := by
  have hRev : r.rev.val = n - r.val := by
    simp only [Fin.val_rev]
    omega
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [scalarTarget, scalarTarget, hRev, Nat.cast_sub (Nat.le_of_lt_succ r.isLt), sub_div, div_self hN]

private theorem scalarMass_move_reflect {n : ℕ} (g : ℝ) (r k : Fin (n+1)) :
    scalarMass n g r k.rev = scalarMass n g r.rev k := by
  simpa only [Fin.rev_rev] using (scalarMass_reflect g r k.rev).symm

/-- The symmetric prior's posterior rule also reflects, including the zero-mass fallback. -/
theorem scalarPosterior_reflect {n : ℕ} (hn : 0 < n) (g : ℝ)
    {p : Fin (n+1) → ℝ} (hp : ∀ r, p r.rev = p r) (k : Fin (n+1)) :
    posteriorMean p (scalarMass n g) (scalarTarget n) (fun _ => 1/2) k.rev =
      1 - posteriorMean p (scalarMass n g) (scalarTarget n) (fun _ => 1/2) k := by
  let m := scalarMass n g
  let s := scalarTarget n
  let z := predictiveMass p m k
  let U := ∑ r, p r * m r k * s r
  have hPred : predictiveMass p m k.rev = z := by
    unfold z predictiveMass
    refine Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_
    simp only [Fin.revPerm_apply, hp, m, scalarMass_move_reflect]
  have hNum : (∑ r, p r * m r k.rev * s r) = z - U := by
    calc
      (∑ r, p r * m r k.rev * s r) =
        ∑ r, p r * m r k * (1 - s r) := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_
          have hR : s r = 1 - s r.rev := by
            simpa only [s, Fin.rev_rev] using scalarTarget_reflect hn r.rev
          simp only [Fin.revPerm_apply, hp, m, scalarMass_move_reflect]
          rw [← hR]
      _ = _ := by
        unfold z U predictiveMass
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one]
  unfold posteriorMean
  rw [hPred, hNum]
  change (if z = 0 then 1/2 else (z-U)/z) = 1 - if z = 0 then 1/2 else U/z
  by_cases hz : z = 0
  · norm_num [hz]
  · simp only [ite_eq_right hz, sub_div, div_self hz]

theorem scalarPosteriorRisk_reflect {n : ℕ} (hn : 0 < n) (g : ℝ)
    {p : Fin (n+1) → ℝ} (hp : ∀ r, p r.rev = p r) (r : Fin (n+1)) :
    let m := scalarMass n g
    let s := scalarTarget n
    let d := posteriorMean p m s (fun _ => 1/2)
    squaredError m s d r.rev = squaredError m s d r := by
  let d := posteriorMean p (scalarMass n g) (scalarTarget n) (fun _ => 1/2)
  change squaredError (scalarMass n g) (scalarTarget n) d r.rev =
    squaredError (scalarMass n g) (scalarTarget n) d r
  unfold squaredError
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  simp only [Fin.revPerm_apply]
  have hMass : scalarMass n g r.rev k = scalarMass n g r k.rev := (scalarMass_move_reflect g r k).symm
  have hd k : d k.rev = 1 - d k := scalarPosterior_reflect hn g hp k
  rw [hMass, hd, scalarTarget_reflect hn]
  ring

theorem ratScalarPosteriorRisk_reflect {n : ℕ} (hn : 0 < n) (g : ℚ)
    {p : Fin (n+1) → ℚ} (hp : ∀ r, p r.rev = p r) (r : Fin (n+1)) :
    ratScalarPosteriorRisk n p g r.rev = ratScalarPosteriorRisk n p g r := by
  have h := scalarPosteriorRisk_reflect hn (g : ℝ) (p := fun r => (p r : ℝ))
    (fun r => congrArg (fun x : ℚ => (x : ℝ)) (hp r)) r
  apply Rat.cast_injective (α := ℝ)
  simp only [cast_ratScalarPosteriorRisk]
  exact h

theorem ratScalarPosteriorRisk_le_of_half {n : ℕ} (hn : 0 < n) (g : ℚ)
    {p : Fin (n+1) → ℚ} (hp : ∀ r, p r.rev = p r) (b : ℚ)
    (hHalf : ∀ r, r.val ≤ n/2 → ratScalarPosteriorRisk n p g r ≤ b)
    (r : Fin (n+1)) : ratScalarPosteriorRisk n p g r ≤ b := by
  by_cases h : r.val ≤ n/2
  · exact hHalf r h
  · rw [← ratScalarPosteriorRisk_reflect hn g hp r]
    refine hHalf _ ?_
    simp only [Fin.val_rev]
    omega


theorem ratEndpointPrior_reflect (n : ℕ) (r : Fin (n+1)) :
    ratEndpointPrior n r.rev = ratEndpointPrior n r := by
  have h₀ : r.rev = 0 ↔ r = Fin.last n := by
    constructor
    · intro hr
      simpa only [Fin.rev_rev, Fin.rev_zero] using congrArg Fin.rev hr
    · rintro rfl
      simp
  have h₁ : r.rev = Fin.last n ↔ r = 0 := by
    constructor
    · intro hr
      simpa only [Fin.rev_rev, Fin.rev_last] using congrArg Fin.rev hr
    · rintro rfl
      simp
  simp only [ratEndpointPrior, h₀, h₁, or_comm]
end Paper.ScalarRisk



