import Paper.ColumnPermutation
import Paper.ScalarRisk.FiniteExperiment

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool

def bitCount (x : Bits n) : Fin (n + 1) := by
  refine ⟨(Finset.univ.filter fun i => x i = true).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)

def representative (r : Fin (n + 1)) : Bits n :=
  fun i => decide (i.val < r.val)

@[simp] theorem bitCount_representative (r : Fin (n + 1)) : bitCount (representative r) = r := by
  apply Fin.ext
  change (Finset.univ.filter fun i : Fin n => decide (i.val < r.val) = true).card = r.val
  let e : {i : Fin n // decide (i.val < r.val) = true} ≃ Fin r.val := {
    toFun i := ⟨i.val.val, of_decide_eq_true i.property⟩
    invFun j := ⟨⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ r.isLt)⟩, decide_eq_true j.isLt⟩
    left_inv i := by ext; rfl
    right_inv j := by ext; rfl }
  simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_congr e

noncomputable def transition (g : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + g) / 2 else (1 - g) / 2

theorem transition_nonneg {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (x y : Bool) :
    0 ≤ transition g x y := by
  have h₀ := hg.1
  have h₁ := hg.2
  unfold transition
  split <;> linarith

@[simp] theorem transition_sum (g : ℝ) (x : Bool) : ∑ y, transition g x y = 1 := by
  cases x <;> simp [transition] <;> ring

theorem transition_comp (g h : ℝ) (x z : Bool) :
    ∑ y, transition g x y * transition h y z = transition (g * h) x z := by
  cases x <;> cases z <;> simp [transition] <;> ring

noncomputable def bitWeight (g : ℝ) (x y : Bits n) : ℝ :=
  ∏ i, transition g (x i) (y i)

theorem bitWeight_nonneg {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (x y : Bits n) :
    0 ≤ bitWeight g x y :=
  Finset.prod_nonneg fun i _ => transition_nonneg hg (x i) (y i)

@[simp] theorem bitWeight_sum (g : ℝ) (x : Bits n) : ∑ y, bitWeight g x y = 1 := by
  unfold bitWeight
  rw [← Fintype.prod_sum (fun i : Fin n => transition g (x i))]
  simp only [transition_sum, Finset.prod_const_one]

/-- The count distribution of the independent calibrated bit responses. -/
noncomputable def countMass (g : ℝ) (x : Bits n) (k : Fin (n + 1)) : ℝ :=
  ∑ y : Bits n, if bitCount y = k then bitWeight g x y else 0

theorem countMass_nonneg {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (x : Bits n) (k : Fin (n + 1)) : 0 ≤ countMass g x k := by
  unfold countMass
  apply Finset.sum_nonneg
  intro y _
  split
  · exact bitWeight_nonneg hg x y
  · exact le_rfl

@[simp] theorem countMass_sum (g : ℝ) (x : Bits n) : ∑ k, countMass g x k = 1 := by
  unfold countMass
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using bitWeight_sum g x

theorem sum_countMass_mul (g : ℝ) (x : Bits n) (f : Fin (n + 1) → ℝ) :
    ∑ k, countMass g x k * f k = ∑ y, bitWeight g x y * f (bitCount y) := by
  simp only [countMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private def reindex (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun y := y ∘ e.symm
  invFun z := z ∘ e
  left_inv y := by funext i; simp
  right_inv z := by funext i; simp

private theorem bitCount_reindex (e : Equiv.Perm (Fin n)) (y : Bits n) :
    bitCount (reindex e y) = bitCount y := by
  apply Fin.ext
  let f : {i : Fin n // reindex e y i = true} ≃ {i : Fin n // y i = true} :=
    e.symm.subtypeEquiv (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype, bitCount] using Fintype.card_congr f

theorem countMass_of_count_eq (g : ℝ) {x x' : Bits n} (h : bitCount x = bitCount x') :
    countMass g x = countMass g x' := by
  have hc := congrArg Fin.val h
  obtain ⟨e, he⟩ := exists_perm_of_count_true_eq x x' hc
  funext k
  unfold countMass
  apply Fintype.sum_equiv (reindex e)
  intro y
  rw [bitCount_reindex]
  congr 1
  unfold bitWeight
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  change transition g (x i) (y i) = transition g (x' (e i)) (y (e.symm (e i)))
  simp [he]

/-- Independent flips with gain h induce a Markov kernel on the count, with total gain g * h. -/
theorem countMass_comp (g h : ℝ) (x : Bits n) (k : Fin (n + 1)) :
    ∑ j, countMass g x j * countMass h (representative j) k = countMass (g * h) x k := by
  rw [sum_countMass_mul]
  have hh (y : Bits n) : countMass h (representative (bitCount y)) k = countMass h y k :=
    congrFun (countMass_of_count_eq h (bitCount_representative (bitCount y))) _
  simp_rw [hh]
  simp only [countMass, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hz
  · unfold bitWeight
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => transition g (x i) b * transition h b (z i))]
    simp only [transition_comp]
  · simp

noncomputable def scalarMass (n : ℕ) (g : ℝ) (r : Fin (n + 1)) :
    Fin (n + 1) → ℝ :=
  countMass g (representative r)

noncomputable def scalarTarget (n : ℕ) (r : Fin (n + 1)) : ℝ := (r.val : ℝ) / n

/-- The minimax risk for estimating the empirical positive fraction from the scalar count. -/
noncomputable def Rn (n : ℕ) (g : ℝ) : ℝ := minimax (scalarMass n g) (scalarTarget n)

theorem scalarTarget_mem (r : Fin (n + 1)) :
    scalarTarget n r ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · simp [scalarTarget, hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_one hn').2 (by exact_mod_cast Nat.le_of_lt_succ r.isLt)

theorem Rn_monotone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Rn n b ≤ Rn n a := by
  by_cases hz : b = 0
  · have : a = b := by linarith
    rw [this]
  have hb₀ : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hz)
  have hp : a / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hb₀.le, (div_le_one hb₀).2 hab⟩
  have hcomp : b * (a / b) = a := by field_simp
  have h := minimax_le_postprocess (scalarMass n b) (scalarTarget n)
    (fun r k => countMass_nonneg ⟨hb₀.le, hb⟩ (representative r) k)
    (scalarMass n (a / b)) (fun j k => countMass_nonneg hp (representative j) k)
    (fun j => countMass_sum (a / b) (representative j))
  have hmass :
      (fun r k => ∑ j, scalarMass n b r j * scalarMass n (a / b) j k) = scalarMass n a := by
    funext r k
    unfold scalarMass
    rw [countMass_comp, hcomp]
  rw [hmass] at h
  exact h

theorem Rn_le_quarter (g : ℝ) (hg : g ∈ Set.Icc (0 : ℝ) 1) : Rn n g ≤ 1 / 4 :=
  (minimax_le _ _ (fun r k => countMass_nonneg hg (representative r) k) (fun _ => 1 / 2)).trans
    (constant_rule_half_le (scalarMass n g) (scalarTarget n)
      (fun r => countMass_sum g (representative r)) scalarTarget_mem)

theorem Rn_eq_clipped (g : ℝ) (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    Rn n g = ⨅ d : Fin (n + 1) → Set.Icc (0 : ℝ) 1,
      worstError (scalarMass n g) (scalarTarget n) (fun y => d y) :=
  minimax_eq_clipped _ _ (fun r k => countMass_nonneg hg (representative r) k) scalarTarget_mem

end Paper.ScalarRisk
