import Paper.HalfCubeTest
import Paper.ScalarRisk.Variance

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

noncomputable def blockTieEvent (V W : Finset (Fin T)) (k : Counts n T) : ℝ :=
  if countBlockSignSum V k * countBlockSignSum W k = 0 then 1 else 0

noncomputable def halfCubeTieRandomizedTest (V W : Finset (Fin T)) (k : Counts n T) : ℝ :=
  blockOppositeEvent V W k + blockTieEvent V W k / 2

theorem halfCubeTieRandomizedTest_mem (V W : Finset (Fin T)) (k : Counts n T) :
    halfCubeTieRandomizedTest V W k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold halfCubeTieRandomizedTest blockOppositeEvent blockTieEvent
  split <;> rename_i hn
  · have h : countBlockSignSum V k * countBlockSignSum W k ≠ 0 := hn.ne
    simp [h]
  · split <;> norm_num [Set.mem_Icc]

private theorem halfCubeTieRandomized_acceptance {α : Type*} [Fintype α] (p a z : α → ℝ) :
    acceptance p (fun k => a k + z k / 2) = acceptance p a + acceptance p z / 2 := by
  simp only [acceptance, mul_add, Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]

theorem blockPopulation_tieMass_eq (q : MaskLaw T) (m : ℕ) {V W : Finset (Fin T)}
    (hVW : Disjoint V W) :
    acceptance (releaseMass q.channel (blockPopulationB m W)) (blockTieEvent V W) =
      acceptance (releaseMass q.channel (blockPopulationA m T)) (blockTieEvent V W) := by
  change expect q.channel (blockPopulationB m W) (blockTieEvent V W) =
    expect q.channel (blockPopulationA m T) (blockTieEvent V W)
  rw [expect_eq_sum_outputWeight, expect_eq_sum_outputWeight]
  simp only [blockTieEvent, ← aggregateBlockSum_eq_countBlockSignSum]
  let f := fun z : ℝ × ℝ => if z.1 * z.2 = 0 then (1 : ℝ) else 0
  change ∑ y, outputWeight q.channel (blockPopulationB m W) y *
    f (aggregateBlockSum V y, aggregateBlockSum W y) =
    ∑ y, outputWeight q.channel (blockPopulationA m T) y *
      f (aggregateBlockSum V y, aggregateBlockSum W y)
  rw [blockPopulation_reflected_law q m hVW]
  apply Finset.sum_congr rfl
  intro y _
  simp [f]

theorem blockPopulation_tieRandomizedAdvantage (q : MaskLaw T) (m : ℕ)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) :
    let p := releaseMass q.channel (blockPopulationA m T)
    let q' := releaseMass q.channel (blockPopulationB m W)
    acceptance p (halfCubeTieRandomizedTest V W) - acceptance q' (halfCubeTieRandomizedTest V W) =
      acceptance p (blockOppositeEvent V W) - acceptance q' (blockOppositeEvent V W) := by
  let p := releaseMass q.channel (blockPopulationA m T)
  let q' := releaseMass q.channel (blockPopulationB m W)
  change acceptance p (fun k => blockOppositeEvent V W k + blockTieEvent V W k / 2) -
    acceptance q' (fun k => blockOppositeEvent V W k + blockTieEvent V W k / 2) = _
  rw [halfCubeTieRandomized_acceptance, halfCubeTieRandomized_acceptance]
  change acceptance p (blockOppositeEvent V W) + acceptance p (blockTieEvent V W) / 2 -
    (acceptance q' (blockOppositeEvent V W) + acceptance q' (blockTieEvent V W) / 2) =
      acceptance p (blockOppositeEvent V W) - acceptance q' (blockOppositeEvent V W)
  have h : acceptance q' (blockTieEvent V W) = acceptance p (blockTieEvent V W) :=
    blockPopulation_tieMass_eq q m hVW
  rw [h]
  ring

/-- Equal-prior accuracy of the better orientation of the block test with random guesses at ties. -/
theorem blockPopulation_tieRandomizedAccuracy_eq (q : MaskLaw T) (m : ℕ)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) :
    let p := releaseMass q.channel (blockPopulationA m T)
    let q' := releaseMass q.channel (blockPopulationB m W)
    let f := halfCubeTieRandomizedTest V W
    max (equalPriorAccuracy p q' f) (equalPriorAccuracy q' p f) =
      1 / 2 + (1 / 2) * |acceptance p (blockOppositeEvent V W) - acceptance q' (blockOppositeEvent V W)| := by
  let p := releaseMass q.channel (blockPopulationA m T)
  let q' := releaseMass q.channel (blockPopulationB m W)
  let f : Counts (2 * m) T → ℝ := halfCubeTieRandomizedTest V W
  have h := blockPopulation_tieRandomizedAdvantage q m hVW
  have hp : ∑ k, p k = 1 := releaseMass_sum q.channel _
  have hq : ∑ k, q' k = 1 := releaseMass_sum q.channel _
  change max (equalPriorAccuracy p q' f) (equalPriorAccuracy q' p f) = _
  have hform (u v : Counts (2 * m) T → ℝ) (hmass : ∑ k, v k = 1) :
      equalPriorAccuracy u v f = (1 + (acceptance u f - acceptance v f)) / 2 := by
    have hc : acceptance v (fun k => 1 - f k) = 1 - acceptance v f := by
      simp [acceptance, mul_sub, Finset.sum_sub_distrib, hmass]
    rw [equalPriorAccuracy, hc]
    ring
  rw [hform p q' hq, hform q' p hp]
  let a := acceptance p (blockOppositeEvent V W) - acceptance q' (blockOppositeEvent V W)
  change acceptance p f - acceptance q' f = a at h
  have h' : acceptance q' f - acceptance p f = -a := by linarith only [h]
  rw [h, h']
  change max ((1 + a) / 2) ((1 + -a) / 2) = 1 / 2 + (1 / 2) * |a|
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, max_eq_left (by linarith)]
    ring
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    rw [abs_of_nonpos ha', max_eq_right (by linarith)]
    ring

theorem blockPopulation_tieRandomizedAccuracy_le (q : MaskLaw T) (m : ℕ)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) :
    let p := releaseMass q.channel (blockPopulationA m T)
    let q' := releaseMass q.channel (blockPopulationB m W)
    let f := halfCubeTieRandomizedTest V W
    max (equalPriorAccuracy p q' f) (equalPriorAccuracy q' p f) ≤
      (1 + D q.channel (2 * m)) / 2 := by
  dsimp only
  rw [blockPopulation_tieRandomizedAccuracy_eq q m hVW]
  have hb := abs_acceptance_sub_le_TV (releaseMass q.channel (blockPopulationA m T))
    (releaseMass q.channel (blockPopulationB m W)) (blockOppositeEvent V W)
    ((releaseMass_sum q.channel _).trans (releaseMass_sum q.channel _).symm) (by
      intro k
      unfold blockOppositeEvent
      split <;> norm_num [Set.mem_Icc])
  have hTV := (D_le_iff q.channel (2 * m) (D q.channel (2 * m))).1 le_rfl _ _
    (blockPopulation_sameCounts m W)
  linarith only [hb.trans hTV]

noncomputable def directInversionErrorFactor (T : ℕ) (g : ℝ) : ℝ :=
  (1 / g ^ 2 - 1) / (4 * (T : ℝ))

open ScalarRisk in
theorem invertGain_squaredError_eq_tableFactor {n T : ℕ} (hn : 0 < n)
    (hT : 0 < T) {g : ℝ} (hg : g ≠ 0) (r : Fin (n + 1)) :
    squaredError (scalarMass n g) (scalarTarget n) (invertGain n g) r =
      ((T : ℝ) / n) * directInversionErrorFactor T g := by
  rw [invertGain_squaredError hn hg]
  unfold directInversionErrorFactor
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

end Paper
