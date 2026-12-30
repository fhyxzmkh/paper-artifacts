import Paper.FiniteRiskPackedBinomialBayes
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Recover the total weighted loss without unpacking an approximate count mass. -/
def packedGridLoss (n s width r : ℕ) (rule : PackedGridComplement) (z : ℕ) : ℕ :=
  z % (2^width-1) * (n*s)^2 - fastPackedGridReward n width r rule z

theorem packedGridLoss_eq {n s width : ℕ} (r : Fin (n+1)) (d q : Fin (n+1) → ℕ)
    (hd : ∀ k, d k ≤ s) (hw : 0 < width)
    (hMass : ∑ k, q k < 2^width-1)
    (hCarry : (∑ k, q k)*((n+1)*(n*s)^2) < 2^width) :
    packedGridLoss n s width r.val (makePackedGridComplement n s width (List.ofFn d))
      (packCyclicDigits (2^width) (fun k : ZMod (n+1) => q ⟨k.val,ZMod.val_lt k⟩)) =
      ∑ k, q k*countGridLoss s d r k := by
  let qZ (k : ZMod (n+1)) := q ⟨k.val,ZMod.val_lt k⟩
  have hSum : (∑ k, q k) = ∑ k, qZ k :=
    Fintype.sum_equiv (ZMod.finEquiv (n+1)).toEquiv _ _ (fun _ => rfl)
  have hZ : ∑ k, qZ k < 2^width-1 := hSum.symm.trans_lt hMass
  have hMassMod := packCyclicDigits_mass_mod (2^width) (one_lt_pow₀ (by decide) hw.ne') qZ hZ
  rw [← hSum] at hMassMod
  unfold packedGridLoss
  rw [fastPackedGridReward_eq r d hd, packedGridReward_packCyclicDigits_eq r d q hw hCarry, hMassMod]
  simpa only [Nat.sub_self, zero_mul, add_zero] using
    (countGridRisk_numerator_eq_reward q _ (le_refl (∑ k, q k)) (countGridLoss_le hd r)).symm

/-- Compute the sparse Bayes lower numerator from one packed reward digit per support point. -/
def packedBinomialBayesNumeratorFast (n a b p l s : ℕ)
    (w : Fin (n+1) → ℕ) (grid : List ℕ) : ℤ :=
  let rule := makePackedGridComplement n s (p+l) grid
  ((List.ofFn fun r : Fin (n+1) => if w r = 0 then 0 else
    w r * packedGridLoss n s (p+l) r.val rule (packedBinomialProduct n a b p l r)).sum : ℕ)

theorem packedBinomialBayesNumeratorFast_eq {n a b p l s : ℕ}
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    (hCarry : (2^p)^2*((n+1)*(n*s)^2) < 2^(p+l))
    (w d : Fin (n+1) → ℕ) (hd : ∀ k, d k ≤ s) :
    packedBinomialBayesNumeratorFast n a b p l s w (List.ofFn d) =
      packedBinomialBayesNumerator n a b p l s w (List.ofFn d) := by
  simp only [packedBinomialBayesNumerator_eq hn hab hl hMass hMask,
    packedBinomialBayesNumeratorFast, List.sum_ofFn]
  apply congrArg (fun m : ℕ => (m : ℤ))
  apply Finset.sum_congr rfl
  intro r _
  split
  · rw [‹w r = 0›, zero_mul]
  · let q := packedBinomialProductMass n a b p l r
    have hq : (∑ k, q k) ≤ (2^p)^2 := packedBinomialProductMass_total_le hn hab hl hMass hMask r
    rw [packedBinomialProduct_eq_pack hn hab hl hMass hMask r]
    rw [packedGridLoss_eq r d q hd (by omega) (hq.trans_lt hMass)
      ((Nat.mul_le_mul_right _ hq).trans_lt hCarry)]

theorem weightedBayesLower_of_packedBinomialReward {n a b p l s den lo : ℕ} (w : Fin (n+1) → ℕ)
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    (hCarry : (2^p)^2*((n+1)*(n*s)^2) < 2^(p+l))
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hD : (grid.all fun v => decide (v ≤ s)) = true)
    (hTest : packedBinomialBayesNumeratorFast n a b p l s w grid * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * ((2 : ℤ)^p)^2 * ((n : ℤ)*s)^2) :
    (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  apply weightedBayesLower_of_packedBinomial w hn hab hl hMass hMask hGrid
  rw [hGrid] at hD hTest ⊢
  have hd k : integralWeightedRule n a b s w k ≤ s :=
    of_decide_eq_true (List.all_eq_true.mp hD _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
  rwa [packedBinomialBayesNumeratorFast_eq hn hab hl hMass hMask hCarry w _ hd] at hTest

end Paper.ScalarRisk

