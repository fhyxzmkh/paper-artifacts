import Paper.ReleaseBridge
import Paper.ColumnPermutation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

open scoped BigOperators

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- Probability that the one-bit randomized response reports its input. -/
noncomputable def truthProb (μ : ℝ) : ℝ := (1 + μ) / 2

/-- Coordinatewise independent randomized response with the stated gain in each column. -/
def IndependentResponse (Q : Channel T) (μ : Fin T → ℝ) : Prop :=
  ∀ x y, Q.weight x y = ∏ t, ExactHiding.bit (fun s => truthProb (μ s)) x y t

theorem cyl_singleton_of_calibrated {Q : Channel T} {μ : Fin T → ℝ}
    (hCal : Calibrated Q μ) (x y : Row T) (t : Fin T) :
    ExactHiding.cyl Finset.univ Q.weight x {t} y =
      ExactHiding.bit (fun s => truthProb (μ s)) x y t := by
  classical
  let p b := ∑ z : Row T, if z t = b then Q.weight x z else 0
  have hpq : p true + p false = 1 := by
    dsimp [p]
    rw [← Finset.sum_add_distrib, ← Q.mass x]
    apply Finset.sum_congr rfl
    intro z _
    cases z t <;> simp
  have hmean : p true - p false = μ t * sign (x t) := by
    rw [← (hCal t).2 x]
    dsimp [p]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    cases z t <;> simp [sign]
  change ExactHiding.cyl Finset.univ Q.weight x {t} y = _
  have hc : ExactHiding.cyl Finset.univ Q.weight x {t} y = p (y t) := by
    simp [ExactHiding.cyl, ExactHiding.agrees, p]
  rw [hc]
  cases hx : x t <;> cases hy : y t <;>
    simp [ExactHiding.bit, hx, hy, truthProb, sign] at hmean ⊢ <;> linarith

theorem calibrated_gain_lt_one_of_pureLDP {Q : Channel T} {μ : Fin T → ℝ} {ε : ℝ}
    (hCal : Calibrated Q μ) (hPriv : PureLDP Q ε) (t : Fin T) : μ t < 1 := by
  classical
  let x : Row T := fun _ => true
  let y : Row T := fun _ => false
  have hmono :
      ExactHiding.cyl Finset.univ Q.weight y {t} y ≤
        Real.exp ε * ExactHiding.cyl Finset.univ Q.weight x {t} y := by
    unfold ExactHiding.cyl
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : ExactHiding.agrees {t} z y
    · simpa [hz] using hPriv y x z
    · simp [hz]
  rw [cyl_singleton_of_calibrated hCal, cyl_singleton_of_calibrated hCal] at hmono
  simp [ExactHiding.bit, x, y] at hmono
  have hp : 0 < truthProb (μ t) := by
    unfold truthProb
    linarith [(hCal t).1]
  have hneg : 0 < 1 - truthProb (μ t) :=
    pos_of_mul_pos_right (hp.trans_le hmono) (Real.exp_nonneg ε)
  unfold truthProb at hneg
  linarith

private theorem cyl_univ_weight (Q : Channel T) (x y : Row T) :
    ExactHiding.cyl Finset.univ Q.weight x Finset.univ y = Q.weight x y := by
  classical
  have h (z : Row T) : ExactHiding.agrees Finset.univ z y ↔ z = y := by
    simp [ExactHiding.agrees, funext_iff]
  simp [ExactHiding.cyl, h]

theorem independentResponse_of_D_eq_zero_of_gain_lt_one {Q : Channel T} {μ : Fin T → ℝ}
    (hn : 2 ≤ n) (hCal : Calibrated Q μ) (hLt : ∀ t, μ t < 1) (hD : D Q n = 0) :
    IndependentResponse Q μ := by
  classical
  intro x y
  have hHide := (D_eq_zero_iff_hides Q n).mp hD
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [← cyl_univ_weight]
  exact ExactHiding.exact_hiding_forces_independence _ _ _ m hHide Q.mass
    (fun x y t => cyl_singleton_of_calibrated hCal x y t)
    (fun t => ⟨by dsimp [truthProb]; linarith [(hCal t).1],
      by dsimp [truthProb]; linarith [hLt t]⟩)
    Finset.univ x y

theorem independentResponse_of_D_eq_zero {Q : Channel T} {μ : Fin T → ℝ} {ε : ℝ}
    (hn : 2 ≤ n) (hCal : Calibrated Q μ) (hPriv : PureLDP Q ε) (hD : D Q n = 0) :
    IndependentResponse Q μ :=
  independentResponse_of_D_eq_zero_of_gain_lt_one hn hCal
    (calibrated_gain_lt_one_of_pureLDP hCal hPriv) hD

private def reindexColumns (e : Fin T → Equiv.Perm (Fin n)) : Matrix n T ≃ Matrix n T where
  toFun y i t := y ((e t).symm i) t
  invFun y i t := y (e t i) t
  left_inv y := by ext i t; simp
  right_inv y := by ext i t; simp

private theorem countPos_reindexColumns (e : Fin T → Equiv.Perm (Fin n))
    (y : Matrix n T) (t : Fin T) :
    countPos (reindexColumns e y) t = countPos y t := by
  have h : {i : Fin n // reindexColumns e y i t = true} ≃ {i : Fin n // y i t = true} :=
    (e t).symm.subtypeEquiv (fun _ => Iff.rfl)
  simpa [countPos, Fintype.card_subtype] using Fintype.card_congr h

theorem releaseMass_eq_of_independentResponse {Q : Channel T} {μ : Fin T → ℝ}
    (hInd : IndependentResponse Q μ) (x x' : Matrix n T) (hx : counts x = counts x')
    (k : Counts n T) : releaseMass Q x k = releaseMass Q x' k := by
  classical
  have hcount (t : Fin T) : countPos x t = countPos x' t :=
    congrArg (fun a : Counts n T => (a t).val) hx
  choose e he using fun t : Fin T =>
    exists_perm_of_count_true_eq (fun i => x i t) (fun i => x' i t) (hcount t)
  unfold releaseMass
  refine Fintype.sum_equiv (reindexColumns e) _ _ (fun y => ?_)
  have hy : counts (reindexColumns e y) = counts y := by
    funext t
    exact Fin.ext (countPos_reindexColumns e y t)
  have hw : outputWeight Q x y = outputWeight Q x' (reindexColumns e y) := by
    simp only [outputWeight, hInd _ _]
    conv_lhs => rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro t _
    let g (i : Fin n) :=
      ExactHiding.bit (fun s => truthProb (μ s)) (x' i) (reindexColumns e y i) t
    refine (Fintype.prod_equiv (e t) _ g ?_)
    intro i
    simp [g, ExactHiding.bit, he, reindexColumns]
  rw [hy, hw]

theorem D_eq_zero_of_independentResponse {Q : Channel T} {μ : Fin T → ℝ}
    (hInd : IndependentResponse Q μ) : D Q n = 0 :=
  (D_eq_zero_iff Q n).mpr fun x x' h =>
    funext (releaseMass_eq_of_independentResponse hInd x x' h)

/-- The exact hiding equivalence in Proposition 8. -/
theorem D_eq_zero_iff_independentResponse {Q : Channel T} {μ : Fin T → ℝ} {ε : ℝ}
    (hn : 2 ≤ n) (hCal : Calibrated Q μ) (hPriv : PureLDP Q ε) :
    D Q n = 0 ↔ IndependentResponse Q μ :=
  ⟨independentResponse_of_D_eq_zero hn hCal hPriv, D_eq_zero_of_independentResponse⟩

end Paper
