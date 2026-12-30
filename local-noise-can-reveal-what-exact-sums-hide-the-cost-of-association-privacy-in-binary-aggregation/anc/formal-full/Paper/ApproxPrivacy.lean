import Paper.ExactBudget

open scoped BigOperators

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

/-- Largest weighted excess between two finite laws, attained by the event with
nonnegative pointwise excess. -/
noncomputable def eventExcess {α : Type*} [Fintype α] (R : ℝ) (p q : α → ℝ) : ℝ :=
  ∑ y, max 0 (p y - R * q y)

theorem eventExcess_le_iff {α : Type*} [Fintype α] (R δ : ℝ) (p q : α → ℝ) :
    eventExcess R p q ≤ δ ↔
      ∀ A : Finset α, ∑ y ∈ A, p y ≤ R * (∑ y ∈ A, q y) + δ := by
  classical
  constructor
  · intro h A
    rw [add_comm (R * (∑ y ∈ A, q y)) δ, ← sub_le_iff_le_add,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ A, max 0 (p y - R * q y) :=
        Finset.sum_le_sum fun _ _ => le_max_right _ _
      _ ≤ eventExcess R p q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _
      _ ≤ δ := h
  · intro h
    let A := Finset.univ.filter fun y => 0 ≤ p y - R * q y
    have hA := h A
    rw [add_comm (R * (∑ y ∈ A, q y)) δ, ← sub_le_iff_le_add,
      Finset.mul_sum, ← Finset.sum_sub_distrib] at hA
    refine le_trans ?_ hA
    unfold eventExcess A
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : 0 ≤ p y - R * q y
    · simp [hy]
    · have hle := le_of_not_ge hy
      simp [hy, max_eq_left hle]

theorem approxLDP_iff_eventExcess (Q : Channel T) (ε δ : ℝ) :
    ApproxLDP Q ε δ ↔ ∀ x x', eventExcess (Real.exp ε) (Q.weight x) (Q.weight x') ≤ δ := by
  constructor
  · intro h x x'
    exact (eventExcess_le_iff _ _ _ _).mpr (h x x')
  · intro h x x'
    exact (eventExcess_le_iff _ _ _ _).mp (h x x')

theorem eventExcess_postprocess_le {α β : Type*} [Fintype α] [Fintype β]
    (R : ℝ) (p q : α → ℝ) (K : α → β → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hmass : ∀ x, ∑ y, K x y = 1) :
    eventExcess R (fun y => ∑ x, p x * K x y) (fun y => ∑ x, q x * K x y) ≤
      eventExcess R p q := by
  classical
  unfold eventExcess
  calc
    _ ≤ ∑ y, ∑ x, max 0 (p x - R * q x) * K x y := by
      apply Finset.sum_le_sum
      intro y _
      apply max_le
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (le_max_left _ _) (hK x y)
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x _
        have hx := mul_le_mul_of_nonneg_right (le_max_right 0 (p x - R * q x)) (hK x y)
        rwa [sub_mul, mul_assoc] at hx
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hmass, mul_one]

theorem calibrated_gain_lt_one_of_approxLDP {Q : Channel T} {μ : Fin T → ℝ} {ε δ : ℝ}
    (hCal : Calibrated Q μ) (hPriv : ApproxLDP Q ε δ) (hδ : δ < 1) (t : Fin T) : μ t < 1 := by
  classical
  let x : Row T := fun _ => true
  let y : Row T := fun _ => false
  let A := Finset.univ.filter (fun z : Row T => z t = false)
  have hA (a : Row T) :
      (∑ z ∈ A, Q.weight a z) = ExactHiding.cyl Finset.univ Q.weight a {t} y := by
    rw [Finset.sum_filter]
    simp [ExactHiding.cyl, ExactHiding.agrees, y]
  have hmon := hPriv y x A
  rw [hA y, hA x, cyl_singleton_of_calibrated hCal, cyl_singleton_of_calibrated hCal] at hmon
  simp [ExactHiding.bit, x, y] at hmon
  by_contra! h
  have hp : 1 ≤ truthProb (μ t) := by
    unfold truthProb
    linarith
  have hn : Real.exp ε * (1 - truthProb (μ t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  linarith

theorem D_eq_zero_iff_independentResponse_of_approxLDP {n : ℕ} {Q : Channel T}
    {μ : Fin T → ℝ} {ε δ : ℝ} (hn : 2 ≤ n) (hCal : Calibrated Q μ)
    (hPriv : ApproxLDP Q ε δ) (hδ : δ < 1) :
    D Q n = 0 ↔ IndependentResponse Q μ :=
  ⟨independentResponse_of_D_eq_zero_of_gain_lt_one hn hCal
    (calibrated_gain_lt_one_of_approxLDP hCal hPriv hδ), D_eq_zero_of_independentResponse⟩

private def bitProb (p : ℝ) (x y : Bool) : ℝ := if x = y then p else 1 - p

private noncomputable def oppositePostprocess (μ : Fin T → ℝ) (x x' : Row T) (z y : Row T) : ℝ :=
  ∏ t, if x t = x' t then bitProb (truthProb (μ t)) (x t) (y t)
    else if maskWith x z t = y t then 1 else 0

private theorem oppositePostprocess_nonneg (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (x x' z y : Row T) :
    0 ≤ oppositePostprocess μ x x' z y := by
  apply Finset.prod_nonneg
  intro t _
  unfold bitProb truthProb
  split
  · split <;> linarith [(hμ t).1, (hμ t).2]
  · split <;> norm_num

private theorem oppositePostprocess_mass (μ : Fin T → ℝ) (x x' z : Row T) :
    ∑ y, oppositePostprocess μ x x' z y = 1 := by
  let f (t : Fin T) (b : Bool) :=
    if x t = x' t then bitProb (truthProb (μ t)) (x t) b
    else if maskWith x z t = b then (1 : ℝ) else 0
  change (∑ y : Row T, ∏ t, f t (y t)) = 1
  rw [← Fintype.prod_sum f]
  have hf (t : Fin T) : (∑ b, f t b) = 1 := by
    by_cases h : x t = x' t
    · cases hx : x' t <;> simp [f, bitProb, h, hx]
    · cases hz : maskWith x z t <;> simp [f, h, hz]
  simp only [hf, Finset.prod_const_one]

private theorem oppositePostprocess_eq {Q : Channel T} {μ : Fin T → ℝ}
    (hInd : IndependentResponse Q μ) (x x' : Row T) (b : Bool) (y : Row T) :
    (∑ z, Q.weight (fun _ => b) z * oppositePostprocess μ x x' z y) =
      Q.weight (if b then x else x') y := by
  let f (t : Fin T) (c : Bool) :=
    bitProb (truthProb (μ t)) b c *
      (if x t = x' t then bitProb (truthProb (μ t)) (x t) (y t)
       else if Bool.xor (Bool.xor (x t) c) true = y t then 1 else 0)
  calc
    _ = ∑ z : Row T, ∏ t, f t (z t) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hInd (fun _ => b) z, oppositePostprocess, ← Finset.prod_mul_distrib]
      rfl
    _ = ∏ t, ∑ c, f t c := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [hInd (if b then x else x') y]
      apply Finset.prod_congr rfl
      intro t _
      change (∑ c, f t c) = bitProb (truthProb (μ t)) ((if b then x else x') t) (y t)
      cases hb : b <;> cases hx : x t <;> cases hx' : x' t <;> cases hy : y t <;>
        simp_all [f, bitProb] <;> ring

/-- For a product response the event excess is largest at the two opposite rows.
The comparison for arbitrary inputs is obtained by relabeling differing bits and
independently resampling matching bits from their common law. -/
theorem IndependentResponse.eventExcess_le_opposite {Q : Channel T} {μ : Fin T → ℝ}
    (hInd : IndependentResponse Q μ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (R : ℝ)
    (x x' : Row T) :
    eventExcess R (Q.weight x) (Q.weight x') ≤
      eventExcess R (Q.weight (fun _ => true)) (Q.weight (fun _ => false)) := by
  have h := eventExcess_postprocess_le R (Q.weight (fun _ => true)) (Q.weight (fun _ => false))
    (oppositePostprocess μ x x') (oppositePostprocess_nonneg μ hμ x x')
    (oppositePostprocess_mass μ x x')
  have htrue (y : Row T) := oppositePostprocess_eq hInd x x' true y
  have hfalse (y : Row T) := oppositePostprocess_eq hInd x x' false y
  simpa only [htrue, hfalse, ite_true, Bool.false_eq_true, ite_false] using h

theorem IndependentResponse.approxLDP_iff_opposite {Q : Channel T} {μ : Fin T → ℝ}
    (hInd : IndependentResponse Q μ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (ε δ : ℝ) :
    ApproxLDP Q ε δ ↔
      eventExcess (Real.exp ε) (Q.weight (fun _ => true)) (Q.weight (fun _ => false)) ≤ δ := by
  rw [approxLDP_iff_eventExcess]
  exact ⟨fun h => h _ _, fun h x x' => (hInd.eventExcess_le_opposite hμ _ x x').trans h⟩

private theorem bitProb_comp (a b : ℝ) (x y : Bool) :
    (∑ z : Bool, bitProb (truthProb a) x z * bitProb (truthProb b) z y) =
      bitProb (truthProb (a * b)) x y := by
  cases x <;> cases y <;> simp [bitProb, truthProb] <;> ring

theorem IndependentResponse.comp_weight {Q K P : Channel T} {a b : Fin T → ℝ}
    (hQ : IndependentResponse Q a) (hK : IndependentResponse K b)
    (hP : IndependentResponse P (fun t => a t * b t)) (x y : Row T) :
    (∑ z, Q.weight x z * K.weight z y) = P.weight x y := by
  let f (t : Fin T) (z : Bool) :=
    bitProb (truthProb (a t)) (x t) z * bitProb (truthProb (b t)) z (y t)
  calc
    _ = ∑ z : Row T, ∏ t, f t (z t) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hQ x z, hK z y, ← Finset.prod_mul_distrib]
      rfl
    _ = ∏ t, ∑ z, f t z := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [hP x y]
      exact Finset.prod_congr rfl (fun t _ => bitProb_comp (a t) (b t) (x t) (y t))

/-- Reducing each gain by an independent output flip preserves event-form
approximate local privacy. -/
theorem IndependentResponse.approxLDP_lowerGain {Q P : Channel T} {μ ν : Fin T → ℝ} {ε δ : ℝ}
    (hQ : IndependentResponse Q μ) (hP : IndependentResponse P ν) (hPriv : ApproxLDP Q ε δ)
    (hPos : ∀ t, 0 < μ t) (hDown : ∀ t, 0 ≤ ν t ∧ ν t ≤ μ t) :
    ApproxLDP P ε δ := by
  let a (t : Fin T) := ν t / μ t
  have ha (t : Fin T) : 0 ≤ a t ∧ a t ≤ 1 :=
    ⟨div_nonneg (hDown t).1 (hPos t).le, (div_le_one (hPos t)).mpr (hDown t).2⟩
  let K := (productMask a ha).channel
  have hK : IndependentResponse K a := productMask_independentResponse a ha
  have he : (fun t => μ t * a t) = ν := by
    funext t
    dsimp [a]
    field_simp [ne_of_gt (hPos t)]
  have hP' : IndependentResponse P (fun t => μ t * a t) := he.symm ▸ hP
  rw [approxLDP_iff_eventExcess] at hPriv ⊢
  intro x x'
  have h := eventExcess_postprocess_le (Real.exp ε) (Q.weight x) (Q.weight x')
    K.weight K.nonneg K.mass
  have hx : (fun y => ∑ z, Q.weight x z * K.weight z y) = P.weight x :=
    funext (hQ.comp_weight hK hP' x)
  have hx' : (fun y => ∑ z, Q.weight x' z * K.weight z y) = P.weight x' :=
    funext (hQ.comp_weight hK hP' x')
  rw [hx, hx'] at h
  exact h.trans (hPriv x x')

end Paper
