import Paper.RateTesting

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

def splitHardCoordinateCounts (t : Fin T) :
    Counts n T ≃ (Fin (n+1) × (Remaining t → Fin (n+1))) where
  toFun k := (k t, fun s => k s.val)
  invFun z s := if h : s = t then z.1 else z.2 ⟨s,h⟩
  left_inv k := by
    funext s
    by_cases h : s = t <;> simp [h]
  right_inv z := by
    ext s
    · simp
    · simp [s.property]

theorem countMass_true_eq_pushSign (n : ℕ) (a : ℝ) :
    ScalarRisk.countMass a (fun _ : Fin n => true) = pushMass ScalarRisk.bitCount (signSampleMass n a) := by
  classical
  funext k
  unfold ScalarRisk.countMass pushMass signSampleMass
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ScalarRisk.bitCount y = k <;> simp [h]

theorem TV_sign_count_opposite_le (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    TV (ScalarRisk.countMass a (fun _ : Fin n => true))
        (ScalarRisk.countMass (-a) (fun _ : Fin n => true)) ≤ Real.sqrt ((n : ℝ)*a^2) := by
  rw [countMass_true_eq_pushSign, countMass_true_eq_pushSign]
  exact (TV_pushMass_le ScalarRisk.bitCount (signSampleMass n a) (signSampleMass n (-a))).trans
    (signSampleMass_oppositeTV_le n ha)

theorem restReportMass_sum (Q : Channel T) (t : Fin T) :
    ∑ y, restReportMass Q t y = 1 := by
  unfold restReportMass
  have hs : (∑ y : Remaining t → Bool, ∑ b : Bool, uniformAverage Q (joinReport t b y)) =
      ∑ z : Bool × (Remaining t → Bool), uniformAverage Q (joinReport t z.1 z.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hs]
  have hh := Fintype.sum_equiv (splitReportEquiv t).symm
    (fun z => uniformAverage Q (joinReport t z.1 z.2)) (uniformAverage Q) (fun _ => rfl)
  exact hh.trans (uniformAverage_sum Q)

theorem idealHardCoordinate_oppositeTV_le (Q : Channel T) (t : Fin T) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    TV (@idealHardCoordinateMass n T Q t a) (idealHardCoordinateMass Q t (-a)) ≤
      Real.sqrt ((n : ℝ)*a^2) := by
  let r := pushMass (@restCounts n T t)
    (fun z : Fin n → Remaining t → Bool => ∏ j, restReportMass Q t (z j))
  have hr : ∀ z, 0 ≤ r z := pushMass_nonneg_of_nonneg _ _ (fun y => Finset.prod_nonneg fun j _ =>
    Finset.sum_nonneg fun _ _ => uniformAverage_nonneg Q _)
  have hm : ∑ z, r z = 1 := by
    simpa only [mul_one, ← Fintype.prod_sum, restReportMass_sum, Finset.prod_const_one] using
      sum_pushMass_expectation (@restCounts n T t)
        (fun z : Fin n → Remaining t → Bool => ∏ j, restReportMass Q t (z j)) (fun _ => 1)
  let p := ScalarRisk.countMass a (fun _ : Fin n => true)
  let q := ScalarRisk.countMass (-a) (fun _ : Fin n => true)
  have he : TV (idealHardCoordinateMass (n := n) Q t a) (idealHardCoordinateMass Q t (-a)) =
      TV (fun z : Fin (n+1) × (Remaining t → Fin (n+1)) => p z.1 * r z.2) (fun z => q z.1 * r z.2) := by
    unfold TV
    congr 1
    exact Fintype.sum_equiv (splitHardCoordinateCounts t) _ _ (fun _ => rfl)
  rw [he, TV_product_common p q r hr hm]
  exact TV_sign_count_opposite_le n ha

end Paper
