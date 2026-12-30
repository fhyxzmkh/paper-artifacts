import Paper.GaussianSupportingPolynomial
import Paper.OppositeTailSign

set_option autoImplicit false

namespace Paper

open Set Filter Topology Polynomial
open scoped Polynomial BigOperators

noncomputable def gaussianShiftRatio (m x : ℝ) : ℝ :=
  Real.exp (m*x-m^2/2)

noncomputable def gaussianLevelCrossing (a Z m : ℝ) : ℝ :=
  (Real.log (a/Z)+m^2/2)/m

noncomputable def gaussianThresholdDifference (R Z m : ℝ) (A : ℝ[X]) (x : ℝ) : ℝ :=
  gaussianThresholdWeight R A x/Z-gaussianShiftRatio m x

noncomputable def gaussianThresholdCuts (R Z m : ℝ) (A : ℝ[X]) : Finset ℝ :=
  insert (gaussianLevelCrossing 1 Z m) (insert (gaussianLevelCrossing R Z m) A.roots.toFinset)

theorem gaussianShiftRatio_lt_level_iff {a Z m : ℝ} (ha : 0 < a) (hZ : 0 < Z) (hm : 0 < m)
    (x : ℝ) : gaussianShiftRatio m x < a/Z ↔ x < gaussianLevelCrossing a Z m := by
  calc
    _ ↔ Real.exp (m*x-m^2/2) < Real.exp (Real.log (a/Z)) := by
      rw [Real.exp_log (div_pos ha hZ),gaussianShiftRatio]
    _ ↔ _ := by
      rw [Real.exp_lt_exp,gaussianLevelCrossing,lt_div_iff₀ hm,mul_comm x m]
      constructor <;> intro h <;> linarith only [h]

theorem gaussian_level_lt_shiftRatio_iff {a Z m : ℝ} (ha : 0 < a) (hZ : 0 < Z) (hm : 0 < m)
    (x : ℝ) : a/Z < gaussianShiftRatio m x ↔ gaussianLevelCrossing a Z m < x := by
  calc
    _ ↔ Real.exp (Real.log (a/Z)) < Real.exp (m*x-m^2/2) := by
      rw [Real.exp_log (div_pos ha hZ),gaussianShiftRatio]
    _ ↔ _ := by
      rw [Real.exp_lt_exp,gaussianLevelCrossing,div_lt_iff₀ hm,mul_comm x m]
      constructor <;> intro h <;> linarith only [h]

theorem gaussianThresholdCuts_card_le {R Z m : ℝ} (A : ℝ[X]) :
    (gaussianThresholdCuts R Z m A).card ≤ A.natDegree+2 := by
  classical
  unfold gaussianThresholdCuts
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' A)))))

private theorem gaussianThresholdWeight_mem_Icc {R : ℝ} (hR : 1 ≤ R) (A : ℝ[X]) (x : ℝ) :
    gaussianThresholdWeight R A x ∈ Icc 1 R := by
  unfold gaussianThresholdWeight
  split <;> simp [hR]

theorem gaussianThresholdDifference_nonzero_off_cuts {R Z m : ℝ} (hR : 1 ≤ R) (hZ : 0 < Z)
    (hm : 0 < m) (A : ℝ[X]) {x : ℝ} (hx : x ∉ gaussianThresholdCuts R Z m A) :
    gaussianThresholdDifference R Z m A x ≠ 0 := by
  classical
  have hcut₁ : x ≠ gaussianLevelCrossing 1 Z m := fun h => hx (h.symm ▸ Finset.mem_insert_self _ _)
  have hcut₂ : x ≠ gaussianLevelCrossing R Z m := fun h =>
    hx (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  intro hz
  unfold gaussianThresholdDifference gaussianThresholdWeight at hz
  by_cases h : 0 < A.eval x
  · rw [ite_eq_left h,sub_eq_zero] at hz
    rcases lt_or_gt_of_ne hcut₂ with he|he
    · exact ((gaussianShiftRatio_lt_level_iff (zero_lt_one.trans_le hR) hZ hm x).mpr he).ne' hz
    · exact ((gaussian_level_lt_shiftRatio_iff (zero_lt_one.trans_le hR) hZ hm x).mpr he).ne hz
  · rw [ite_eq_right h,sub_eq_zero] at hz
    rcases lt_or_gt_of_ne hcut₁ with he|he
    · exact ((gaussianShiftRatio_lt_level_iff zero_lt_one hZ hm x).mpr he).ne' hz
    · exact ((gaussian_level_lt_shiftRatio_iff zero_lt_one hZ hm x).mpr he).ne hz

theorem gaussianThresholdDifference_constSign {R Z m : ℝ} (hR : 1 ≤ R) (hZ : 0 < Z)
    (hm : 0 < m) {A : ℝ[X]} (hA : A ≠ 0) :
    signConstantAwayFrom (gaussianThresholdDifference R Z m A) (gaussianThresholdCuts R Z m A) := by
  classical
  intro x y hxy hcut
  have hnoroot (u : ℝ) (hu : u ∈ Icc x y) : A.eval u ≠ 0 := by
    intro he
    have hmR : u ∈ A.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hA).mpr he)
    rcases hcut u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmR)) with ht|ht
    · exact ht.not_ge hu.1
    · exact ht.not_ge hu.2
  have hsign : 0 < A.eval x ↔ 0 < A.eval y := by
    constructor
    · intro hxn
      by_contra hyn
      obtain ⟨z,hz,haz⟩ := intermediate_value_Icc' hxy A.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (A.eval y) (A.eval x) from ⟨le_of_not_gt hyn,hxn.le⟩)
      exact hnoroot z hz haz
    · intro hyn
      by_contra hxn
      obtain ⟨z,hz,haz⟩ := intermediate_value_Icc hxy A.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (A.eval x) (A.eval y) from ⟨le_of_not_gt hxn,hyn.le⟩)
      exact hnoroot z hz haz
  have hcross (u : ℝ) (hu : u ∈ gaussianThresholdCuts R Z m A) : x<u ↔ y<u := by
    rcases hcut u hu with h|h
    · exact ⟨fun hx => (lt_asymm h hx).elim,fun hy => hxy.trans_lt hy⟩
    · exact ⟨fun _ => h,fun _ => hxy.trans_lt h⟩
  unfold gaussianThresholdDifference gaussianThresholdWeight
  by_cases hx : 0<A.eval x
  · rw [ite_eq_left hx,ite_eq_left (hsign.mp hx),sub_pos,sub_pos,
      gaussianShiftRatio_lt_level_iff (zero_lt_one.trans_le hR) hZ hm,
      gaussianShiftRatio_lt_level_iff (zero_lt_one.trans_le hR) hZ hm]
    exact hcross _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · rw [ite_eq_right hx,ite_eq_right (fun hy => hx (hsign.mpr hy)),sub_pos,sub_pos,
      gaussianShiftRatio_lt_level_iff zero_lt_one hZ hm,gaussianShiftRatio_lt_level_iff zero_lt_one hZ hm]
    exact hcross _ (Finset.mem_insert_self _ _)

theorem gaussianThresholdDifference_tail_left {R Z m : ℝ} (hR : 1 ≤ R) (hZ : 0 < Z)
    (hm : 0 < m) (A : ℝ[X]) : ∀ᶠ x in atBot, 0 < gaussianThresholdDifference R Z m A x := by
  filter_upwards [eventually_lt_atBot (gaussianLevelCrossing 1 Z m)] with x hx
  have he := (gaussianShiftRatio_lt_level_iff zero_lt_one hZ hm x).mpr hx
  exact sub_pos.mpr (he.trans_le
    (div_le_div_of_nonneg_right (gaussianThresholdWeight_mem_Icc hR A x).1 hZ.le))

theorem gaussianThresholdDifference_tail_right {R Z m : ℝ} (hR : 1 ≤ R) (hZ : 0 < Z)
    (hm : 0 < m) (A : ℝ[X]) : ∀ᶠ x in atTop, gaussianThresholdDifference R Z m A x < 0 := by
  filter_upwards [eventually_gt_atTop (gaussianLevelCrossing R Z m)] with x hx
  have he := (gaussian_level_lt_shiftRatio_iff (zero_lt_one.trans_le hR) hZ hm x).mpr hx
  exact sub_neg.mpr ((div_le_div_of_nonneg_right (gaussianThresholdWeight_mem_Icc hR A x).2 hZ.le).trans_lt he)

theorem exists_gaussianThresholdDifference_signProduct {R Z m : ℝ}
    (hR : 1 ≤ R) (hZ : 0 < Z) (hm : 0 < m) {A : ℝ[X]} (hA : A ≠ 0) :
    ∃ J : Finset ℝ, J ⊆ gaussianThresholdCuts R Z m A ∧ J.card ≤ A.natDegree+2 ∧ Odd J.card ∧
      ∀ x ∉ gaussianThresholdCuts R Z m A, 0 <
        gaussianThresholdDifference R Z m A x*(∏ c ∈ J, (c-x)) := by
  obtain ⟨J,hJ,hOdd,hF⟩ := exists_odd_sign_matching_product _ _
    (fun _ hx => gaussianThresholdDifference_nonzero_off_cuts hR hZ hm A hx)
    (gaussianThresholdDifference_constSign hR hZ hm hA)
    (gaussianThresholdDifference_tail_left hR hZ hm A)
    (gaussianThresholdDifference_tail_right hR hZ hm A)
  exact ⟨J,hJ,(Finset.card_le_card hJ).trans (gaussianThresholdCuts_card_le A),hOdd,hF⟩

end Paper

