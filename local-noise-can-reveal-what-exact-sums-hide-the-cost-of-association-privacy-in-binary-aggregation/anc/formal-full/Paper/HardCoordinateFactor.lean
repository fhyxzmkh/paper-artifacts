import Paper.HardCoordinateLaws

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

abbrev Remaining (t : Fin T) := {s : Fin T // s ≠ t}

def joinReport (t : Fin T) (b : Bool) (y : Remaining t → Bool) : Row T :=
  fun s => if h : s = t then b else y ⟨s, h⟩

@[simp] theorem joinReport_at (t : Fin T) (b : Bool) (y : Remaining t → Bool) :
    joinReport t b y t = b := by simp [joinReport]

@[simp] theorem joinReport_off (t : Fin T) (b : Bool) (y : Remaining t → Bool) (s : Remaining t) :
    joinReport t b y s.val = y s := by simp [joinReport, s.property]

def splitReportEquiv (t : Fin T) : Row T ≃ (Bool × (Remaining t → Bool)) where
  toFun u := (u t, fun s => u s.val)
  invFun z := joinReport t z.1 z.2
  left_inv := by
    intro u
    funext s
    by_cases h : s = t
    · subst s
      simp
    · simp [joinReport, h]
  right_inv := by
    intro z
    ext <;> simp

theorem flipAt_joinReport (t : Fin T) (b : Bool) (y : Remaining t → Bool) :
    flipAt t (joinReport t b y) = joinReport t (!b) y := by
  funext s
  by_cases h : s = t
  · subst s
    simp
  · simp [h, joinReport]

noncomputable def restReportMass (Q : Channel T) (t : Fin T) (y : Remaining t → Bool) : ℝ :=
  ∑ b, uniformAverage Q (joinReport t b y)

theorem comparisonReportLaw_weight_split (Q : Channel T) (t : Fin T)
    (a : ℝ) (ha : |a| ≤ 1) (b : Bool) (y : Remaining t → Bool) :
    (comparisonReportLaw Q t a ha).weight (joinReport t b y) =
      ((1 + a * sign b) / 2) * restReportMass Q t y := by
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have hs : uniformAverage Q (joinReport t b y) + uniformAverage Q (joinReport t (!b) y) =
      restReportMass Q t y := by
    cases b <;> simp [restReportMass, add_comm]
  change comparisonReportDensity Q t a (joinReport t b y) / (Fintype.card (Row T) : ℝ) = _
  unfold comparisonReportDensity fairBitMarginal
  rw [joinReport_at, flipAt_joinReport]
  unfold uniformOutputDensity
  rw [← mul_add, hs]
  field_simp

def splitMatrixReport (t : Fin T) :
    Matrix n T ≃ ((Fin n → Bool) × (Fin n → Remaining t → Bool)) where
  toFun u := (fun j => u j t, fun j s => u j s.val)
  invFun z := fun j => joinReport t (z.1 j) (z.2 j)
  left_inv := fun _ => funext fun _ => (splitReportEquiv t).left_inv _
  right_inv := by intro z; ext <;> simp

def restCounts {t : Fin T} (v : Fin n → Remaining t → Bool) (s : Remaining t) : Fin (n + 1) :=
  binaryCount (fun i => v i s)

private theorem pushMass_separate {A B U V : Type*} [Fintype A] [Fintype B]
    (f : A → U) (g : B → V) (p : A → ℝ) (q : B → ℝ) (u : U) (v : V) :
    pushMass (fun z : A × B => (f z.1, g z.2)) (fun z => p z.1 * q z.2) (u,v) =
      pushMass f p u * pushMass g q v := by
  classical
  unfold pushMass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : f a = u <;> by_cases hb : g b = v <;> simp [ha, hb]

theorem comparisonReport_counts_split (Q : Channel T) (t : Fin T) (a : ℝ) (ha : |a| ≤ 1)
    (k : Counts n T) :
    pushMass counts (fun u : Matrix n T => ∏ j, (comparisonReportLaw Q t a ha).weight (u j)) k =
      ScalarRisk.countMass a (fun _ => true) (k t) *
        pushMass restCounts (fun z : Fin n → Remaining t → Bool => ∏ j, restReportMass Q t (z j))
          (fun s : Remaining t => k s.val) := by
  classical
  let p (y : Fin n → Bool) := ScalarRisk.bitWeight a (fun _ => true) y
  let q (z : Fin n → Remaining t → Bool) := ∏ j, restReportMass Q t (z j)
  have hh :
      pushMass counts (fun u : Matrix n T => ∏ j, (comparisonReportLaw Q t a ha).weight (u j)) k =
        pushMass (fun z : (Fin n → Bool) × (Fin n → Remaining t → Bool) =>
          (binaryCount z.1, restCounts z.2)) (fun z => p z.1 * q z.2)
          (k t, fun s : Remaining t => k s.val) := by
    unfold pushMass
    refine Fintype.sum_equiv (splitMatrixReport t) _ _ fun u => ?_
    have hk : counts u = k ↔ (binaryCount (splitMatrixReport t u).1, restCounts (splitMatrixReport t u).2) =
        (k t, fun s : Remaining t => k s.val) := by
      constructor
      · rintro rfl
        rfl
      · intro h
        funext s
        by_cases he : s = t
        · subst s
          exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨s, he⟩
    have hw : (∏ j, (comparisonReportLaw Q t a ha).weight (u j)) =
        p (splitMatrixReport t u).1 * q (splitMatrixReport t u).2 := by
      unfold p q ScalarRisk.bitWeight
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      change (comparisonReportLaw Q t a ha).weight (u j) =
        ScalarRisk.transition a true (u j t) * restReportMass Q t (fun s => u j s.val)
      have he : joinReport t (u j t) (fun s => u j s.val) = u j :=
        (splitReportEquiv t).left_inv (u j)
      nth_rw 1 [← he]
      rw [comparisonReportLaw_weight_split]
      cases u j t <;> simp [ScalarRisk.transition, sign, sub_eq_add_neg]
    simp only [hk, hw]
  rw [hh, pushMass_separate]
  congr 1
  unfold pushMass ScalarRisk.countMass
  apply Finset.sum_congr rfl
  intro y _
  have he : binaryCount y = ScalarRisk.bitCount y := rfl
  by_cases h : binaryCount y = k t <;> simp [p, ← he, h]

end Paper
