import Paper.FiniteRiskPackedBinomial
import Paper.FiniteRiskPackedReward

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Evaluate risk upper bounds with packed Bernoulli powers and one packed reward
coefficient, sharing the grid encoding across the tested interval. -/
def packedBinomialRewardUpperRange (n a b p l s den hi i len : ℕ) (grid : List ℕ) : Bool :=
  let width := p+l
  let rule := makePackedGridComplement n s width grid
  let scale := (2^p)^2 * (n*s)^2
  (List.ofFn fun j : Fin len =>
    let r : Fin (n+1) := ⟨(i+j.val)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let score := fastPackedGridReward n width r.val rule (packedBinomialProduct n a b p l r)
    decide ((scale-score)*den ≤ hi*scale)).all id

theorem packedBinomialRewardUpperRange_sound {n a b p l s den hi i len : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+len)
    (hd : ∀ k, d k ≤ s) (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    (hWidth : (2^p)^2*((n+1)*(n*s)^2) < 2^(p+l))
    (hTest : packedBinomialRewardUpperRange n a b p l s den hi i len (List.ofFn d) = true) :
    (∑ k, integralCountMass n a b r k * countGridLoss s d r k)*den ≤ hi*(a+b)^n*(n*s)^2 := by
  let j : Fin len := ⟨r.val-i, by omega⟩
  have hIdx : (⟨(i+j.val)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = r := by
    exact Fin.ext ((congrArg (fun m => m%(n+1)) (Nat.add_sub_of_le hr₁)).trans
      (Nat.mod_eq_of_lt r.isLt))
  let q := packedBinomialProductMass n a b p l r
  let z := packedBinomialProduct n a b p l r
  unfold packedBinomialRewardUpperRange at hTest
  have hTrue := List.all_eq_true.mp hTest _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hIdxVal : (i+j.val)%(n+1) = r.val := congrArg Fin.val hIdx
  simp only [id_eq, hIdxVal] at hTrue
  have hTest' : ((2^p)^2*(n*s)^2 - fastPackedGridReward n (p+l) r.val
      (makePackedGridComplement n s (p+l) (List.ofFn d)) z)*den ≤ hi*(2^p)^2*(n*s)^2 := by
    simpa only [z, mul_assoc] using of_decide_eq_true hTrue
  have hQ : (∑ k, q k) ≤ (2^p)^2 := packedBinomialProductMass_total_le hn hab hl hMass hMask r
  refine countGridRisk_upper_of_packedReward r d (integralCountMass n a b r) q hd
    (integralCountMass_total n a b r) (packedBinomialProductMass_scaled_le hn hab hl hMass hMask r)
    hQ (by positivity) ?_ hTest'
  rw [fastPackedGridReward_eq r d hd, show z = _ from packedBinomialProduct_eq_pack hn hab hl hMass hMask r]
  exact packedGridReward_packCyclicDigits_eq r d q (by omega) ((Nat.mul_le_mul_right _ hQ).trans_lt hWidth)

theorem integralWeightedRisk_upper_of_packedBinomialReward {n a b p l s den hi i len : ℕ}
    (w : Fin (n+1) → ℕ) (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+len)
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    (hWidth : (2^p)^2*((n+1)*(n*s)^2) < 2^(p+l))
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hD : (grid.all fun v => decide (v ≤ s)) = true)
    (hTest : packedBinomialRewardUpperRange n a b p l s den hi i len grid = true) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [hGrid] at hD hTest
  have hd k : integralWeightedRule n a b s w k ≤ s :=
    of_decide_eq_true (List.all_eq_true.mp hD _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
  have hBound := packedBinomialRewardUpperRange_sound r _ hr₁ hr₂ hd hn hab hl hMass hMask hWidth hTest
  have hCast : ((∑ k, integralCountMass n a b r k *
      countGridLoss s (integralWeightedRule n a b s w) r k : ℕ) : ℤ)*den ≤
      (hi : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
    have hBound' : (∑ k, integralCountMass n a b r k * countGridLoss s (integralWeightedRule n a b s w) r k)*den ≤
        hi*((a+b)^n*(n*s)^2) := by simpa only [mul_assoc] using hBound
    exact_mod_cast hBound'
  rw [← endpointRiskRow_eq_intGridSum] at hCast
  simpa [endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralWeightedRisk] using hCast

end Paper.ScalarRisk

