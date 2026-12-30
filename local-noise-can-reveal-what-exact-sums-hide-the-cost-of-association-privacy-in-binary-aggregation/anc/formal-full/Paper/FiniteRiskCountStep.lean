import Paper.FiniteRiskReflection

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

private abbrev OtherReports {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i} → Bool

private def fillReport {n : ℕ} (i : Fin n) (z : OtherReports i) (b : Bool) : Bits n :=
  fun j => if h : j = i then b else z ⟨j, h⟩

private def splitReport {n : ℕ} (i : Fin n) : Bits n ≃ OtherReports i × Bool where
  toFun y := (fun j => y j.val, y i)
  invFun z := fillReport i z.1 z.2
  left_inv y := by
    funext j
    by_cases hj : j = i <;> simp [fillReport, hj]
  right_inv z := by
    apply Prod.ext
    · funext j
      exact dite_eq_right j.property
    · exact dite_eq_left rfl

private theorem fillReport_count_succ {n : ℕ} (i : Fin n) (z : OtherReports i) :
    (bitCount (fillReport i z true)).val = (bitCount (fillReport i z false)).val+1 := by
  let F (b : Bool) := Finset.univ.filter fun j : Fin n => fillReport i z b j = true
  have hF : F true = insert i (F false) := by
    ext j
    by_cases hj : j = i <;> simp [F, fillReport, hj]
  change (F true).card = (F false).card+1
  rw [hF, Finset.card_insert_of_notMem]
  simp [F, fillReport]

private noncomputable def otherReportWeight {n : ℕ} (g : ℝ) (i : Fin n) (x : Bits n)
    (z : OtherReports i) : ℝ :=
  ∏ j : {j : Fin n // j ≠ i}, transition g (x j.val) (z j)

private theorem countExpectation_split {n : ℕ} (g : ℝ) (x : Bits n) (i : Fin n)
    (f : Fin (n+1) → ℝ) :
    (∑ k, countMass g x k * f k) =
      ∑ z : OtherReports i, otherReportWeight g i x z *
        (transition g (x i) false * f (bitCount (fillReport i z false)) +
         transition g (x i) true * f (bitCount (fillReport i z true))) := by
  have hFactor (z : OtherReports i) (b : Bool) :
      bitWeight g x (fillReport i z b) = otherReportWeight g i x z * transition g (x i) b := by
    have hProd :
        (∏ j ∈ Finset.univ.erase i, transition g (x j) (fillReport i z b j)) =
          otherReportWeight g i x z := by
      unfold otherReportWeight
      let v (j : Fin n) := transition g (x j) (fillReport i z b j)
      have hFinite : Finset.univ.erase i = Finset.univ.filter fun j => j ≠ i := by
        ext j
        simp
      rw [hFinite, ← Finset.prod_subtype_eq_prod_filter (p := fun j => j ≠ i) v, Finset.subtype_univ]
      apply Finset.prod_congr rfl
      intro j _
      simp [v, fillReport, j.property]
    unfold bitWeight
    rw [← Finset.prod_erase_mul (Finset.univ) (fun j => transition g (x j) (fillReport i z b j)) (Finset.mem_univ i),
      hProd]
    simp [fillReport]
  rw [sum_countMass_mul]
  calc
    _ = ∑ z : OtherReports i × Bool,
        bitWeight g x (fillReport i z.1 z.2) * f (bitCount (fillReport i z.1 z.2)) := by
      apply Fintype.sum_equiv (splitReport i)
      intro y
      change _ = bitWeight g x ((splitReport i).symm ((splitReport i) y)) *
        f (bitCount ((splitReport i).symm ((splitReport i) y)))
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      have hBool : (Finset.univ : Finset Bool) = {false,true} := by decide
      rw [hBool]
      simp [hFactor, mul_add, mul_assoc]

/-- Changing one raw count increases the expectation of an increasing count statistic
by at most the gain times its maximal one-count increment. -/
theorem countExpectation_step {n : ℕ} {g L : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (f : Fin (n+1) → ℝ)
    (hf : ∀ k : Fin n, f k.succ - f k.castSucc ∈ Set.Icc (0 : ℝ) L) (i : Fin n) :
    (∑ k, scalarMass n g i.succ k * f k) -
      (∑ k, scalarMass n g i.castSucc k * f k) ∈ Set.Icc (0 : ℝ) (g*L) := by
  let x₀ := representative i.castSucc
  let x₁ := representative i.succ
  let w := otherReportWeight g i x₀
  have h₀ : x₀ i = false := by simp [x₀, representative]
  have h₁ : x₁ i = true := by simp [x₁, representative]
  have hx (j : {j : Fin n // j ≠ i}) : x₁ j.val = x₀ j.val := by
    have hj : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
    have hb : j.val.val < i.val+1 ↔ j.val.val < i.val := by omega
    simp [x₀, x₁, representative, hb]
  have hw (z : OtherReports i) : otherReportWeight g i x₁ z = w z := by
    simp only [w, otherReportWeight, hx]
  have hw₀ (z : OtherReports i) : 0 ≤ w z := by
    unfold w otherReportWeight
    exact Finset.prod_nonneg fun j _ => transition_nonneg hg (x₀ j.val) (z j)
  have hws : ∑ z, w z = 1 := by
    unfold w otherReportWeight
    rw [← Fintype.prod_sum (fun (j : {j : Fin n // j ≠ i}) (b : Bool) =>
      transition g (x₀ j.val) b)]
    simp only [transition_sum, Finset.prod_const_one]
  let Δ := fun z : OtherReports i => f (bitCount (fillReport i z true)) -
    f (bitCount (fillReport i z false))
  have hΔ (z : OtherReports i) : Δ z ∈ Set.Icc (0 : ℝ) L := by
    have he := fillReport_count_succ i z
    let k : Fin n :=
      ⟨(bitCount (fillReport i z false)).val, by have hh := (bitCount (fillReport i z true)).isLt; omega⟩
    have hfalse : bitCount (fillReport i z false) = k.castSucc := Fin.ext rfl
    have htrue : bitCount (fillReport i z true) = k.succ := Fin.ext he
    simpa only [Δ, hfalse, htrue] using hf k
  have hDiff :
      (∑ k, countMass g x₁ k * f k) - (∑ k, countMass g x₀ k * f k) =
        ∑ z, w z * (g * Δ z) := by
    rw [countExpectation_split g x₁ i f, countExpectation_split g x₀ i f, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [hw, h₀, h₁, transition, Δ, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
    change w z * _ - w z * _ = _
    ring
  change (∑ k, countMass g x₁ k * f k) - (∑ k, countMass g x₀ k * f k) ∈ _
  rw [hDiff]
  constructor
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (hw₀ z) (mul_nonneg hg.1 (hΔ z).1)
  · calc
      _ ≤ ∑ z, w z * (g*L) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ z).2 hg.1) (hw₀ z)
      _ = _ := by rw [← Finset.sum_mul, hws, one_mul]

end Paper.ScalarRisk