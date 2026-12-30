import Paper.FiniteRiskFloorSharedRows

open scoped BigOperators
open Polynomial

set_option autoImplicit false

namespace Paper.ScalarRisk

private theorem polynomial_eval_eq_bounded_sum {m : ℕ} (P : ℕ[X])
    (h : P.natDegree ≤ m) (B : ℕ) :
    P.eval B = ∑ k : Fin (m+1), P.coeff k.val * B^k.val := by
  conv_lhs => rw [Polynomial.as_sum_range' P (m+1) (by omega), Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun k => P.coeff k * B^k) (m+1)).symm

private theorem packedPolynomialCoeff {m width : ℕ} (P : ℕ[X])
    (hDegree : P.natDegree ≤ m) (hWidth : 0 < width) (hMass : P.eval 1 < 2^width)
    (k : Fin (m+1)) :
    ((P.eval (2^width) >>> (width*k.val)) &&& (2^width-1)) = P.coeff k.val := by
  have hTotal : (∑ j : Fin (m+1), P.coeff j.val) < 2^width := by
    simpa only [polynomial_eval_eq_bounded_sum P hDegree 1, one_pow, mul_one] using hMass
  rw [packedDigit_eq, polynomial_eval_eq_bounded_sum P hDegree]
  exact packedFiniteDigit_eq width _ hTotal hWidth k

/-- Reverse the bounded reward so that the central coefficient of the product sums
the count-mass weights against the rule's reward. -/
def gridComplement (n s r : ℕ) (grid : List ℕ) : List ℕ :=
  (grid.map fun d => (n*s)^2 - (((n : ℤ)*d-(s : ℤ)*r)^2).toNat).reverse

private theorem reverse_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (fun k => f k.rev) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_ofFn]
  · intro k _ _
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1
    exact Fin.ext (by simp [Fin.val_rev]; omega)

private theorem gridComplement_eq_ofFn {n s : ℕ} (r : Fin (n+1)) (d : Fin (n+1) → ℕ) :
    gridComplement n s r.val (List.ofFn d) =
      List.ofFn (fun k => (n*s)^2 - countGridLoss s d r k.rev) := by
  rw [gridComplement, List.map_ofFn, reverse_ofFn]
  rfl

def packedGridReward (n s width r : ℕ) (grid : List ℕ) (z : ℕ) : ℕ :=
  let B := (2 : ℕ)^width
  let scored := z * packMassList B (gridComplement n s r grid)
  (scored >>> (width*n)) &&& (B-1)

theorem packedGridReward_eval_eq {n s width : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (P : ℕ[X])
    (hP : P.natDegree ≤ n) (hWidth : 0 < width)
    (hMass : P.eval 1 * ((n+1)*(n*s)^2) < 2^width) :
    packedGridReward n s width r.val (List.ofFn d) (P.eval (2^width)) =
      ∑ k : Fin (n+1), P.coeff k.val * ((n*s)^2-countGridLoss s d r k) := by
  let g := fun k : Fin (n+1) => (n*s)^2-countGridLoss s d r k
  let Q := ofCoeffList (gridComplement n s r.val (List.ofFn d))
  have hQList : gridComplement n s r.val (List.ofFn d) = List.ofFn (fun k => g k.rev) :=
    gridComplement_eq_ofFn r d
  have hQ : Q.natDegree ≤ n := by
    unfold Q
    rw [hQList]
    exact degree_ofCoeffList_le n _ (by simp)
  have hCoeff (k : Fin (n+1)) : Q.coeff (n-k.val) = g k := by
    have hIdx : k.rev.val = n-k.val := by simp [Fin.val_rev]
    rw [← hIdx]
    simp only [Q, hQList, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left k.rev.isLt, Option.getD_some, Fin.eta, Fin.rev_rev]
  have hQBound : Q.eval 1 ≤ (n+1)*(n*s)^2 := by
    rw [polynomial_eval_eq_bounded_sum Q hQ]
    simp only [one_pow, mul_one]
    calc
      _ ≤ ∑ _ : Fin (n+1), (n*s)^2 := by
        apply Finset.sum_le_sum
        intro k _
        have h := hCoeff k.rev
        rw [show n-k.rev.val = k.val by simp [Fin.val_rev]; omega] at h
        rw [h]
        exact Nat.sub_le _ _
      _ = _ := by simp
  have hEval : (P*Q).eval 1 < 2^width := by
    rw [Polynomial.eval_mul]
    exact (Nat.mul_le_mul_left _ hQBound).trans_lt hMass
  have hDegree : (P*Q).natDegree ≤ n+n := natDegree_mul_le.trans (Nat.add_le_add hP hQ)
  have hDigit := packedPolynomialCoeff (P*Q) hDegree hWidth hEval
    (⟨n, by omega⟩ : Fin (n+n+1))
  simp only [packedGridReward, packMassList_eq, ← Polynomial.eval_mul]
  change (((P*Q).eval (2^width) >>> (width*n)) &&& (2^width-1)) = _
  rw [hDigit, Polynomial.coeff_mul]
  change (∑ ij ∈ Finset.antidiagonal n, P.coeff ij.1 * Q.coeff ij.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => congrArg (P.coeff k.val * ·) (hCoeff k)

theorem packedGridReward_convolution_eq {n s width : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (left right : List ℕ)
    (hLeft : left.length ≤ r.val+1) (hRight : right.length ≤ n-r.val+1)
    (hWidth : 0 < width)
    (hMass : (∑ k : Fin (n+1), floorConvolvedMass left right k.val) *
      ((n+1)*(n*s)^2) < 2^width) :
    packedGridReward n s width r.val (List.ofFn d)
      (packMassList (2^width) left * packMassList (2^width) right) =
      ∑ k : Fin (n+1), floorConvolvedMass left right k.val *
        ((n*s)^2-countGridLoss s d r k) := by
  let P := ofCoeffList left * ofCoeffList right
  have hP : P.natDegree ≤ n := natDegree_mul_le.trans <|
    (Nat.add_le_add (degree_ofCoeffList_le r.val left hLeft)
      (degree_ofCoeffList_le (n-r.val) right hRight)).trans (by omega)
  have hEval : P.eval 1 * ((n+1)*(n*s)^2) < 2^width := by
    rw [polynomial_eval_eq_bounded_sum P hP]
    simpa only [one_pow, mul_one, P, floorConvolvedMass] using hMass
  rw [packMassList_eq, packMassList_eq, ← Polynomial.eval_mul]
  exact packedGridReward_eval_eq r d P hP hWidth hEval

private theorem packMassList_ofFn_eq {m : ℕ} (B : ℕ) (d : Fin (m+1) → ℕ) :
    packMassList B (List.ofFn d) = ∑ k, d k * B^k.val := by
  rw [packMassList_eq, polynomial_eval_eq_bounded_sum _ (degree_ofCoeffList_le m _ (by simp))]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left k.isLt, Option.getD_some, Fin.eta]

/-- Three packed polynomial coefficients shared by all evaluation rows of a fixed rule. -/
structure PackedGridComplement where
  constantTerm : ℕ
  linearTerm : ℕ
  quadraticTerm : ℕ

def makePackedGridComplement (n s width : ℕ) (grid : List ℕ) : PackedGridComplement :=
  let B := (2 : ℕ)^width
  ⟨ packMassList B (grid.map (fun d => n^2*(s^2-d^2))).reverse,
    packMassList B (grid.map (fun d => 2*n*s*d)).reverse,
    packMassList B (grid.map (fun _ => s^2)).reverse ⟩

def PackedGridComplement.eval (p : PackedGridComplement) (r : ℕ) : ℕ :=
  p.constantTerm + r*p.linearTerm - r^2*p.quadraticTerm

theorem packedGridComplement_eval_eq {n s width : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (hd : ∀ k, d k ≤ s) :
    (makePackedGridComplement n s width (List.ofFn d)).eval r.val =
      packMassList (2^width) (gridComplement n s r.val (List.ofFn d)) := by
  let B := (2 : ℕ)^width
  let g := fun k : Fin (n+1) => (n*s)^2-countGridLoss s d r k.rev
  let c := fun k : Fin (n+1) => n^2*(s^2-(d k.rev)^2)
  let l := fun k : Fin (n+1) => 2*n*s*d k.rev
  let q := fun _ : Fin (n+1) => s^2
  have hPoint (k : Fin (n+1)) : g k + r.val^2*q k = c k + r.val*l k := by
    have hLoss := countGridLoss_le hd r k.rev
    have hD : (d k.rev)^2 ≤ s^2 := Nat.pow_le_pow_left (hd k.rev) _
    apply Int.ofNat.inj
    change ((g k + r.val^2*q k : ℕ) : ℤ) = ((c k + r.val*l k : ℕ) : ℤ)
    simp only [g, c, l, q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub hLoss, Nat.cast_sub hD, cast_countGridLoss]
    ring
  have hSum : (∑ k, g k * B^k.val) + r.val^2*(∑ k, q k*B^k.val) =
      (∑ k, c k * B^k.val) + r.val*(∑ k, l k*B^k.val) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Nat.mul_assoc, ← Nat.add_mul, hPoint]
  simp only [makePackedGridComplement, PackedGridComplement.eval, List.map_ofFn,
    reverse_ofFn, Function.comp_apply, gridComplement_eq_ofFn, packMassList_ofFn_eq]
  change (∑ k, c k*B^k.val) + r.val*(∑ k, l k*B^k.val) - r.val^2*(∑ k, q k*B^k.val) =
    ∑ k, g k*B^k.val
  omega

/-- The same single coefficient using the shared quadratic encoding of the rule. -/
def fastPackedGridReward (n width r : ℕ) (p : PackedGridComplement) (z : ℕ) : ℕ :=
  ((z*p.eval r) >>> (width*n)) &&& (2^width-1)

theorem fastPackedGridReward_eq {n s width : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (hd : ∀ k, d k ≤ s) (z : ℕ) :
    fastPackedGridReward n width r.val (makePackedGridComplement n s width (List.ofFn d)) z =
      packedGridReward n s width r.val (List.ofFn d) z := by
  simp only [fastPackedGridReward, packedGridReward, packedGridComplement_eval_eq r d hd]

/-- The upper risk of a lower mass model can be computed from its reward dot product. -/
theorem countGridRisk_numerator_eq_reward {Y : Type*} [Fintype Y] {S M : ℕ}
    (q loss : Y → ℕ) (hq : (∑ k, q k) ≤ S) (hLoss : ∀ k, loss k ≤ M) :
    (∑ k, q k*loss k) + (S-∑ k, q k)*M = S*M - ∑ k, q k*(M-loss k) := by
  have h : (∑ k, q k*loss k) + (∑ k, q k*(M-loss k)) = (∑ k, q k)*M := by
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, ← Nat.mul_add, Nat.add_sub_of_le (hLoss _)]
  rw [Nat.sub_mul]
  have hle := Nat.mul_le_mul_right M hq
  omega

theorem countGridRisk_upper_of_packedReward {n s width den hi D S : ℕ}
    (r : Fin (n+1)) (d p q : Fin (n+1) → ℕ) (hd : ∀ k, d k ≤ s)
    (hp : ∑ k, p k = D) (hqp : ∀ k, D*q k ≤ S*p k)
    (hq : (∑ k, q k) ≤ S) (hS : 0 < S) {z : ℕ}
    (hReward : fastPackedGridReward n width r.val
        (makePackedGridComplement n s width (List.ofFn d)) z =
      ∑ k, q k*((n*s)^2-countGridLoss s d r k))
    (hTest : (S*(n*s)^2 - fastPackedGridReward n width r.val
        (makePackedGridComplement n s width (List.ofFn d)) z)*den ≤ hi*S*(n*s)^2) :
    (∑ k, p k*countGridLoss s d r k)*den ≤ hi*D*(n*s)^2 := by
  rw [hReward, ← countGridRisk_numerator_eq_reward q _ hq (countGridLoss_le hd r)] at hTest
  exact countGridRisk_upper_of_int p q _ hp hqp (countGridLoss_le hd r) hS hTest

def floorCountRewardUpperRange (n a b S width s den hi i l : ℕ) (grid : List ℕ) : Bool :=
  let B := (2 : ℕ)^width
  let left := binomialFloorRowsFrom a b l (binomialFloorList i a b S)
  let right := binomialFloorRowsFrom b a l (binomialFloorList (n-(i+l-1)) b a S)
  let mass := List.zipWith (fun x y => packMassList B x * packMassList B y) left right.reverse
  let gridPack := makePackedGridComplement n s width grid
  let scale := S^2*(n*s)^2
  (List.zipWith (fun z r => decide ((scale - fastPackedGridReward n width r gridPack z) *
    den ≤ hi*scale)) mass (List.ofFn fun j : Fin l => i+j.val)).all id

theorem floorCountRewardUpperRange_of_tests {n a b S width s den hi i l : ℕ}
    (r : Fin (n+1)) (d : Fin (n+1) → ℕ) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l)
    (hil : i+l ≤ n+1) (hd : ∀ k, d k ≤ s) (hab : 0 < a+b) (hS : 0 < S)
    (hw₀ : 0 < width) (hw : S^2*((n+1)*(n*s)^2) < 2^width)
    (hTest : floorCountRewardUpperRange n a b S width s den hi i l (List.ofFn d) = true) :
    (∑ k, integralCountMass n a b r k * countGridLoss s d r k)*den ≤ hi*(a+b)^n*(n*s)^2 := by
  let j : Fin l := ⟨r.val-i, by omega⟩
  let x := binomialFloorList r.val a b S
  let y := binomialFloorList (n-r.val) b a S
  let z := packMassList (2^width) x * packMassList (2^width) y
  have hStart : i+j.val = r.val := Nat.add_sub_of_le hr₁
  have hRev (k : Fin l) : n-(i+l-1)+k.rev.val = n-(i+k.val) := by
    simp only [Fin.val_rev]
    have := k.isLt
    omega
  simp only [floorCountRewardUpperRange, binomialFloorRowsFrom_eq, reverse_ofFn,
    zipWith_ofFn, hRev] at hTest
  have hTest' := List.all_eq_true.mp hTest _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  simp only [id_eq, hStart] at hTest'
  have hTestReal : (S^2*(n*s)^2 - fastPackedGridReward n width r.val
      (makePackedGridComplement n s width (List.ofFn d)) z)*den ≤ hi*S^2*(n*s)^2 := by
    simpa only [z, x, y, mul_assoc] using of_decide_eq_true hTest'
  have hQ : (∑ k : Fin (n+1), floorCountMass n a b S r k) ≤ S^2 :=
    floorConvolvedMass_total_le hab r _ _
      (fun k => by simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le r.val a b S k)
      (fun k => by simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le (n-r.val) b a S k)
  refine countGridRisk_upper_of_packedReward r d (integralCountMass n a b r)
    (floorCountMass n a b S r) hd (integralCountMass_total n a b r)
    (floorCountMass_scaled_le n a b S r) hQ (pow_pos hS 2) ?_ hTestReal
  rw [fastPackedGridReward_eq r d hd]
  exact packedGridReward_convolution_eq r d x y (binomialFloorList_length _ _ _ _).le
    (binomialFloorList_length _ _ _ _).le hw₀ ((Nat.mul_le_mul_right _ hQ).trans_lt hw)

theorem packedGridReward_packCyclicDigits_eq {n s width : ℕ} (r : Fin (n+1))
    (d q : Fin (n+1) → ℕ) (hWidth : 0 < width)
    (hMass : (∑ k, q k)*((n+1)*(n*s)^2) < 2^width) :
    packedGridReward n s width r.val (List.ofFn d)
      (packCyclicDigits (2^width) (fun k : ZMod (n+1) => q ⟨k.val,ZMod.val_lt k⟩)) =
      ∑ k, q k*((n*s)^2-countGridLoss s d r k) := by
  let P := ofCoeffList (List.ofFn q)
  have hP : P.natDegree ≤ n := degree_ofCoeffList_le n _ (by simp)
  have hCoeff (k : Fin (n+1)) : P.coeff k.val = q k := by
    simp only [P, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left k.isLt, Option.getD_some, Fin.eta]
  have hPacked : P.eval (2^width) =
      packCyclicDigits (2^width) (fun k : ZMod (n+1) => q ⟨k.val,ZMod.val_lt k⟩) := by
    rw [polynomial_eval_eq_bounded_sum P hP, packCyclicDigits]
    simp only [hCoeff]
    exact Fintype.sum_equiv (ZMod.finEquiv (n+1)).toEquiv _ _ (fun _ => rfl)
  have hEval : P.eval 1 * ((n+1)*(n*s)^2) < 2^width := by
    simpa only [polynomial_eval_eq_bounded_sum P hP, hCoeff, one_pow, mul_one] using hMass
  simpa only [hPacked, hCoeff] using packedGridReward_eval_eq r d P hP hWidth hEval

end Paper.ScalarRisk

