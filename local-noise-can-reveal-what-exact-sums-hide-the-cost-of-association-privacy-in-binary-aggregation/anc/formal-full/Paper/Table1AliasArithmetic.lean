import Paper.Table1Alias

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace Paper

variable {a b : ℕ}

theorem table1_axisMoment_first_histogram (p : Table1BlockCounts a b → ℝ) (r : ℝ) :
    table1AxisMoment p (fun z => z.1.val) r =
      ∑ i : Fin (a+1), (∑ j : Fin (b+1), p (i,j)) * r^i.val := by
  rw [table1AxisMoment, Fintype.sum_prod_type]
  simp_rw [← sum_mul]

theorem table1_axisMoment_second_histogram (p : Table1BlockCounts a b → ℝ) (r : ℝ) :
    table1AxisMoment p (fun z => z.2.val) r =
      ∑ j : Fin (b+1), (∑ i : Fin (a+1), p (i,j)) * r^j.val := by
  rw [table1AxisMoment, Fintype.sum_prod_type, sum_comm]
  simp_rw [← sum_mul]

/-- Integer numerator of an axis moment with base A/B, using the
common power denominator B^k. -/
def table1AxisMomentNumerator (C : Table1BlockCounts a b → ℕ)
    (c : Table1BlockCounts a b → ℕ) (k A B : ℕ) : ℕ :=
  ∑ z, C z * (A^(c z) * B^(k-c z))

theorem table1_axisMoment_le_scaled_rows (p : Table1BlockCounts a b → ℝ)
    (C : Table1BlockCounts a b → ℕ) (c : Table1BlockCounts a b → ℕ)
    {k D A B : ℕ} (hD : 0 < D) (hB : 0 < B)
    (hc : ∀ z, c z ≤ k) (hp : ∀ z, p z ≤ (C z : ℝ)/D) :
    table1AxisMoment p c ((A : ℝ)/B) ≤
      (table1AxisMomentNumerator C c k A B : ℝ) / ((D : ℝ)*(B : ℝ)^k) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  unfold table1AxisMoment table1AxisMomentNumerator
  push_cast
  rw [sum_div]
  apply sum_le_sum
  intro z _
  refine (mul_le_mul_of_nonneg_right (hp z) (by positivity)).trans_eq ?_
  have hPow : ((A : ℝ)/B)^(c z) = (A : ℝ)^(c z)*(B : ℝ)^(k-c z)/(B : ℝ)^k := by
    have he : (B : ℝ)^k = (B : ℝ)^(c z)*(B : ℝ)^(k-c z) := by
      rw [← pow_add, Nat.add_sub_of_le (hc z)]
    rw [div_pow, he]
    field_simp [hB'.ne']
  rw [hPow, div_mul_div_comm]

/-- A common-denominator row majorant gives a rational upper bound on
the product of the two axis moments. Its certificate is an integer comparison. -/
theorem table1_axisMoment_product_le_of_scaled_rows (p : Table1BlockCounts a b → ℝ)
    (C : Table1BlockCounts a b → ℕ) (c : Table1BlockCounts a b → ℕ)
    {k D A B U S : ℕ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (hc : ∀ z, c z ≤ k) (hp0 : ∀ z, 0 ≤ p z) (hp : ∀ z, p z ≤ (C z : ℝ)/D)
    (hCert : (table1AxisMomentNumerator C c k A B * table1AxisMomentNumerator C c k B A)*S ≤
      U*(D^2*(A*B)^k)) :
    table1AxisMoment p c ((A : ℝ)/B) * table1AxisMoment p c (((A : ℝ)/B)⁻¹) ≤ (U : ℝ)/S := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hPlus := table1_axisMoment_le_scaled_rows p C c (A := A) hD hB hc hp
  have hMinus := table1_axisMoment_le_scaled_rows p C c (A := B) hD hA hc hp
  have hNonneg : 0 ≤ table1AxisMoment p c ((B : ℝ)/A) :=
    sum_nonneg fun z _ => mul_nonneg (hp0 z) (by positivity)
  rw [inv_div]
  refine (mul_le_mul hPlus hMinus hNonneg (by positivity)).trans ?_
  rw [div_mul_div_comm]
  have he : ((D : ℝ)*(B : ℝ)^k)*((D : ℝ)*(A : ℝ)^k) =
      (D : ℝ)^2*((A : ℝ)*B)^k := by rw [mul_pow]; ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity) hS').2
  exact_mod_cast hCert

theorem table1_chernoffBound_le_of_rational_product (p : Table1BlockCounts a b → ℝ)
    (c : Table1BlockCounts a b → ℕ) (m H : ℕ) {A B U S u d : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hS : 0 < S) (hd : 0 < d)
    (hp : ∀ z, 0 ≤ p z)
    (hm : table1AxisMoment p c ((A : ℝ)/B) *
      table1AxisMoment p c (((A : ℝ)/B)⁻¹) ≤ (U : ℝ)/S)
    (hCert : (2*U^m*B^H)*d ≤ u*(S^m*A^H)) :
    table1ChernoffBound p c ((A : ℝ)/B) m H ≤ (u : ℝ)/d := by
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ table1AxisMoment p c r :=
    sum_nonneg fun z _ => mul_nonneg (hp z) (pow_nonneg hr _)
  have hPow :=
    pow_le_pow_left₀ (mul_nonneg (hNonneg _ (by positivity)) (hNonneg _ (by positivity))) hm m
  calc
    _ ≤ 2*((U : ℝ)/S)^m / (((A : ℝ)/B)^H) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) (by positivity)
    _ = (2*(U : ℝ)^m*(B : ℝ)^H)/((S : ℝ)^m*(A : ℝ)^H) := by
      rw [div_pow, div_pow]
      field_simp [hA'.ne', hB'.ne', hS'.ne']
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) hd').2
      exact_mod_cast hCert

end Paper
