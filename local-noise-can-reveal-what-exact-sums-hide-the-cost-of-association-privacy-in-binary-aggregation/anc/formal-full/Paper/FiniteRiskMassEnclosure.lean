import Paper.ScalarRisk.Bayes

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem weightedSum_le_of_pointwise (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {m₁ m₂ : X → ℝ} (h : ∀ x, m₁ x ≤ m₂ x) :
    (∑ x, w x * m₁ x) ≤ ∑ x, w x * m₂ x :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

private theorem weightedSum_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) : 0 ≤ ∑ x, w x * m x :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hm x)

omit [Fintype Y] in
private theorem posteriorMean_eq_weightedSum_div {p : X → ℝ} {m : X → Y → ℝ}
    (t : X → ℝ) (f : Y → ℝ) (y : Y) (h : predictiveMass p m y ≠ 0) :
    posteriorMean p m t f y = (∑ x, (p x * t x) * m x y) / predictiveMass p m y := by
  rw [posteriorMean, ite_eq_right h]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype Y] in
/-- A finite posterior mean stays in the target interval, including zero marginal mass. -/
theorem posteriorMean_mem_unitInterval {p : X → ℝ} {m : X → Y → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hm : ∀ x y, 0 ≤ m x y) {t : X → ℝ}
    (ht : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) {f : Y → ℝ}
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (y : Y) :
    posteriorMean p m t f y ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hzero : predictiveMass p m y = 0
  · simpa only [posteriorMean, hzero, ite_true] using hf y
  rw [posteriorMean_eq_weightedSum_div t f y hzero]
  have hZ : 0 < predictiveMass p m y :=
    lt_of_le_of_ne (weightedSum_nonneg p hp (fun x => hm x y)) (Ne.symm hzero)
  refine ⟨div_nonneg (weightedSum_nonneg _ (fun x => mul_nonneg (hp x) (ht x).1)
    (fun x => hm x y)) hZ.le, (div_le_one hZ).2 ?_⟩
  unfold predictiveMass
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht x).2 (hp x)) (hm x y)

omit [Fintype Y] in
/-- A multiplicative likelihood enclosure controls posterior means uniformly in reports. -/
theorem abs_posteriorMean_sub_le_of_mass_bounds {p : X → ℝ} {m r : X → Y → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hr : ∀ x y, 0 ≤ r x y) {t : X → ℝ}
    (ht : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) (f : Y → ℝ) (y : Y)
    {L U e : ℝ} (hL : 0 < L) (he : 0 ≤ e) (hWidth : U ≤ L + e * L)
    (hLower : ∀ x y, L * r x y ≤ m x y) (hUpper : ∀ x y, m x y ≤ U * r x y) :
    |posteriorMean p m t f y - posteriorMean p r t f y| ≤ e := by
  let N := ∑ x, (p x * t x) * m x y
  let N₀ := ∑ x, (p x * t x) * r x y
  let Z := predictiveMass p m y
  let Z₀ := predictiveMass p r y
  have sumBounds (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
      L * (∑ x, w x * r x y) ≤ (∑ x, w x * m x y) ∧
        (∑ x, w x * m x y) ≤ U * (∑ x, w x * r x y) := by
    constructor
    · simpa only [Finset.mul_sum, mul_left_comm L] using
        weightedSum_le_of_pointwise w hw (fun x => hLower x y)
    · simpa only [Finset.mul_sum, mul_left_comm U] using
        weightedSum_le_of_pointwise w hw (fun x => hUpper x y)
  obtain ⟨hZlo, hZhi⟩ : L * Z₀ ≤ Z ∧ Z ≤ U * Z₀ := sumBounds p hp
  obtain ⟨hNlo, hNhi⟩ : L * N₀ ≤ N ∧ N ≤ U * N₀ :=
    sumBounds (fun x => p x * t x) fun x => mul_nonneg (hp x) (ht x).1
  have hZ₀ : 0 ≤ Z₀ := weightedSum_nonneg p hp (fun x => hr x y)
  by_cases hz : Z₀ = 0
  · have hz' : Z = 0 := by rw [hz, mul_zero] at hZlo hZhi; exact le_antisymm hZhi hZlo
    simpa only [posteriorMean, show predictiveMass p m y = 0 from hz',
      show predictiveMass p r y = 0 from hz, ite_true, sub_self, abs_zero] using he
  have hZ₀pos : 0 < Z₀ := lt_of_le_of_ne hZ₀ (Ne.symm hz)
  have hZpos : 0 < Z := (mul_pos hL hZ₀pos).trans_le hZlo
  have hN₀ : 0 ≤ N₀ := weightedSum_nonneg _ (fun x => mul_nonneg (hp x) (ht x).1) (fun x => hr x y)
  have hNZ : N₀ ≤ Z₀ := by
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht x).2 (hp x)) (hr x y)
  have hD : 0 ≤ N₀ / Z₀ := div_nonneg hN₀ hZ₀
  have hNmax : U * N₀ ≤ L * N₀ + e * Z := calc
    U * N₀ ≤ (L + e * L) * N₀ := mul_le_mul_of_nonneg_right hWidth hN₀
    _ = L * N₀ + e * (L * N₀) := by ring
    _ ≤ L * N₀ + e * Z := add_le_add_right
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hNZ hL.le).trans hZlo) he) _
  rw [posteriorMean_eq_weightedSum_div t f y hZpos.ne',
    posteriorMean_eq_weightedSum_div t f y hz]
  change |N / Z - N₀ / Z₀| ≤ e
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hZpos]
    calc
      N ≤ L * N₀ + e * Z := hNhi.trans hNmax
      _ = (N₀ / Z₀) * (L * Z₀) + e * Z := by
        rw [← mul_assoc, mul_comm (N₀ / Z₀) L, mul_assoc, div_mul_cancel₀ _ hz]
      _ ≤ (N₀ / Z₀) * Z + e * Z := add_le_add_left (mul_le_mul_of_nonneg_left hZlo hD) _
      _ = _ := by ring
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hZpos]
    calc
      (N₀ / Z₀ - e) * Z = (N₀ / Z₀) * Z - e * Z := by ring
      _ ≤ (N₀ / Z₀) * (U * Z₀) - e * Z := sub_le_sub_right
        (mul_le_mul_of_nonneg_left hZhi hD) _
      _ = U * N₀ - e * Z := by
        rw [← mul_assoc, mul_comm (N₀ / Z₀) U, mul_assoc, div_mul_cancel₀ _ hz]
      _ ≤ N := (sub_le_iff_le_add).2 (hNmax.trans (add_le_add_left hNlo _))

/-- Transfer an exact finite Bayes certificate through a multiplicative mass enclosure. -/
theorem posteriorCertificate_of_mass_bounds {p : X → ℝ} {m r : X → Y → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hm : ∀ x y, 0 ≤ m x y) (hr : ∀ x y, 0 ≤ r x y)
    (hrSum : ∀ x, ∑ y, r x y = 1) {t : X → ℝ}
    (ht : ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) (f : Y → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    {L U e : ℝ} (hL : 0 < L) (hU : 0 ≤ U) (he : 0 ≤ e) (hWidth : U ≤ L + e * L)
    (hLower : ∀ x y, L * r x y ≤ m x y) (hUpper : ∀ x y, m x y ≤ U * r x y)
    {a b : ℝ}
    (ha : a ≤ priorError p r t (posteriorMean p r t f))
    (hb : ∀ x, squaredError r t (posteriorMean p r t f) x ≤ b) :
    L * a ≤ priorError p m t (posteriorMean p m t f) ∧
      ∀ x, squaredError m t (posteriorMean p m t f) x ≤ U * (b + 2 * e) := by
  let d := posteriorMean p m t f
  let d₀ := posteriorMean p r t f
  have hlow (x : X) : L * squaredError r t d x ≤ squaredError m t d x := by
    unfold squaredError
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hLower x y) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · calc
      L * a ≤ L * priorError p r t d₀ := mul_le_mul_of_nonneg_left ha hL.le
      _ ≤ L * priorError p r t d := mul_le_mul_of_nonneg_left
        (posteriorMean_isBayes hp hr t f d) hL.le
      _ ≤ priorError p m t d := by
        unfold priorError
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hlow x) (hp x)
  · intro x
    have hLoss (y : Y) : (d y - t x)^2 ≤ (d₀ y - t x)^2 + 2 * e := by
      have hD := posteriorMean_mem_unitInterval hp hm ht hf y
      have hD₀ := posteriorMean_mem_unitInterval hp hr ht hf y
      have hdist := abs_posteriorMean_sub_le_of_mass_bounds hp hr ht f y hL he hWidth hLower hUpper
      change d y ∈ Set.Icc (0 : ℝ) 1 at hD
      change d₀ y ∈ Set.Icc (0 : ℝ) 1 at hD₀
      change |d y - d₀ y| ≤ e at hdist
      have hsum : |d y + d₀ y - 2 * t x| ≤ 2 :=
        abs_le.2 ⟨by linarith [(ht x).2, hD.1, hD₀.1], by linarith [(ht x).1, hD.2, hD₀.2]⟩
      have h := mul_le_mul hdist hsum (abs_nonneg _) he
      rw [← abs_mul] at h
      have hh := (le_abs_self ((d y - d₀ y) * (d y + d₀ y - 2 * t x))).trans h
      nlinarith only [hh]
    have hComp : squaredError r t d x ≤ b + 2 * e := calc
      squaredError r t d x ≤ ∑ y, r x y * ((d₀ y - t x)^2 + 2 * e) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hLoss y) (hr x y)
      _ = squaredError r t d₀ x + 2 * e := by
        simp only [squaredError, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrSum, one_mul]
      _ ≤ _ := add_le_add_left (hb x) _
    calc
      squaredError m t d x ≤ U * squaredError r t d x := by
        unfold squaredError
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hUpper x y) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hComp hU

/-- A multiplicative enclosure of one bit scales to every report count. -/
theorem scalarMass_bounds_of_transition_bounds (n : ℕ) {g g₀ l u : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hg₀ : g₀ ∈ Set.Icc 0 1) (hl : 0 ≤ l)
    (hLower : ∀ x y, l * transition g₀ x y ≤ transition g x y)
    (hUpper : ∀ x y, transition g x y ≤ u * transition g₀ x y)
    (r k : Fin (n + 1)) :
    l ^ n * scalarMass n g₀ r k ≤ scalarMass n g r k ∧
      scalarMass n g r k ≤ u ^ n * scalarMass n g₀ r k := by
  have hprod (x y : Bits n) :
      l ^ n * bitWeight g₀ x y ≤ bitWeight g x y ∧
        bitWeight g x y ≤ u ^ n * bitWeight g₀ x y := by
    have heq (a : ℝ) :
        (∏ i : Fin n, a * transition g₀ (x i) (y i)) = a ^ n * bitWeight g₀ x y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, bitWeight]
    constructor
    · rw [← heq l]
      apply Finset.prod_le_prod₀
      · exact fun i _ => mul_nonneg hl (transition_nonneg hg₀ _ _)
      · exact fun i _ => hLower _ _
    · rw [← heq u]
      apply Finset.prod_le_prod₀
      · exact fun i _ => transition_nonneg hg _ _
      · exact fun i _ => hUpper _ _
  unfold scalarMass countMass
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  constructor
  · apply Finset.sum_le_sum
    intro y _
    split
    · exact (hprod _ y).1
    · rfl
  · apply Finset.sum_le_sum
    intro y _
    split
    · exact (hprod _ y).2
    · rfl

end Paper.ScalarRisk

