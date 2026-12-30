import Paper.Characteristic

set_option autoImplicit false

namespace Paper

variable {T m r : ℕ}

def exchangeRow (I : Finset (Fin T)) (a b : Row T) : Row T :=
  fun t => if t ∈ I then b t else a t

private noncomputable def replicateRowIndex (m r : ℕ) : (Fin m × Bool) ⊕ Fin r ≃ Fin (2 * m + r) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm])

private def pairRow (a b c : Row T) {m r : ℕ} : (Fin m × Bool) ⊕ Fin r → Row T
  | .inl (_, s) => if s then a else b
  | .inr _ => c

noncomputable def repeatedPair (m r : ℕ) (a b c : Row T) : Matrix (2 * m + r) T :=
  fun i => pairRow a b c ((replicateRowIndex m r).symm i)

private theorem countPos_eq_sum (x : Matrix (2 * m + r) T) (t : Fin T) :
    countPos x t = ∑ i, if x i t = true then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [countPos]

private theorem repeatedPair_countPos (m r : ℕ) (a b c : Row T) (t : Fin T) :
    countPos (repeatedPair m r a b c) t =
      m * ((if a t then 1 else 0) + (if b t then 1 else 0)) + r * (if c t then 1 else 0) := by
  rw [countPos_eq_sum]
  let e := replicateRowIndex m r
  rw [← Fintype.sum_equiv e
    (fun i => if pairRow a b c i t = true then (1 : ℕ) else 0)
    (fun i => if repeatedPair m r a b c i t = true then (1 : ℕ) else 0) (fun i => by
      simp [repeatedPair, e]), Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases hc : c t <;> simp [pairRow, hc, Nat.add_comm]

theorem repeatedPair_exchange_counts (m r : ℕ) (I : Finset (Fin T)) (a b c : Row T) :
    counts (repeatedPair m r a b c) =
      counts (repeatedPair m r (exchangeRow I a b) (exchangeRow I b a) c) := by
  funext t
  apply Fin.ext
  simp only [counts_val, repeatedPair_countPos]
  by_cases ht : t ∈ I <;> simp [exchangeRow, ht, Nat.add_comm]

theorem repeatedPair_characteristic (m r : ℕ) (Q : Channel T) (θ : Fin T → ℝ) (a b c : Row T) :
    aggregateCharacteristic Q θ (repeatedPair m r a b c) =
      (rowCharacteristic Q θ a * rowCharacteristic Q θ b) ^ m * rowCharacteristic Q θ c ^ r := by
  rw [aggregateCharacteristic_eq_prod]
  let e := replicateRowIndex m r
  rw [← Fintype.prod_equiv e
    (fun i => rowCharacteristic Q θ (pairRow a b c i))
    (fun i => rowCharacteristic Q θ (repeatedPair m r a b c i)) (fun i => by
      simp [repeatedPair, e]), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [pairRow]

theorem replicated_swap_characteristic_bound (m r : ℕ) (Q : Channel T) (θ : Fin T → ℝ)
    (I : Finset (Fin T)) (a b c : Row T) :
    ‖(rowCharacteristic Q θ a * rowCharacteristic Q θ b) ^ m * rowCharacteristic Q θ c ^ r -
      (rowCharacteristic Q θ (exchangeRow I a b) * rowCharacteristic Q θ (exchangeRow I b a)) ^ m *
        rowCharacteristic Q θ c ^ r‖ ≤ 2 * D Q (2 * m + r) := by
  simpa only [repeatedPair_characteristic] using aggregateCharacteristic_sameTotals_bound Q θ
    (repeatedPair m r a b c) (repeatedPair m r (exchangeRow I a b) (exchangeRow I b a) c)
    (repeatedPair_exchange_counts m r I a b c)

theorem sum_repeatedPair {M : Type*} [AddCommMonoid M] (m r : ℕ) (a b c : Row T)
    (f : Row T → M) :
    ∑ i, f (repeatedPair m r a b c i) = m • (f a + f b) + r • f c := by
  let e := replicateRowIndex m r
  rw [← Fintype.sum_equiv e (fun i => f (pairRow a b c i))
    (fun i => f (repeatedPair m r a b c i)) (fun i => by simp [repeatedPair, e]),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pairRow]

end Paper