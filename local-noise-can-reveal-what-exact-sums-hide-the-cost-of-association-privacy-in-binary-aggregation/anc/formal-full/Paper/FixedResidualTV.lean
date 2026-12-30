import Paper.FairLikelihood
import Paper.FairCount
import Paper.SmoothingCore

set_option autoImplicit false

namespace Paper

variable {T : ℕ} {m : Fin T → ℕ}

private theorem recoverOffsets_prefix_congr (b : CountOffset T) (w z : Fin T → ℤ)
    (t : Fin T) (h : ∀ j, j < t → w j = z j) :
    integerPrefix (recoverOffsets b w) t = integerPrefix (recoverOffsets b z) t := by
  have hstep (l : ℕ) : ∀ j : Fin T, j.val = l → j < t →
      recoverOffsets b w j = recoverOffsets b z j := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro j hj hjt
      have hp : integerPrefix (recoverOffsets b w) j = integerPrefix (recoverOffsets b z) j := by
        funext s
        exact ih s.val (hj ▸ s.isLt) ⟨s.val, s.isLt.trans j.isLt⟩ rfl (s.isLt.trans hjt)
      rw [recoverOffsets_step, recoverOffsets_step, hp, h j hjt]
  funext j
  exact hstep j.val ⟨j.val, j.isLt.trans t.isLt⟩ rfl j.isLt

theorem selectedRawSigns_predictable (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t)) :
    Predictable (fun t k => selectedRawSigns a i k t) := by
  intro t w z h
  dsimp only [selectedRawSigns]
  rw [recoverOffsets_prefix_congr a.offset (fiberIntegers w) (fiberIntegers z) t]
  intro j hj
  simp only [fiberIntegers, h j hj]

noncomputable def fairGridWeight (m : Fin T → ℕ) : ℝ := ∏ t, fairSampleWeight (m t)

private theorem fairGridWeight_pos (m : Fin T → ℕ) : 0 < fairGridWeight m := by
  exact Finset.prod_pos fun t _ => pow_pos (by norm_num) _

theorem fairGridWeight_sum (m : Fin T → ℕ) : ∑ _ : FairGrid m, fairGridWeight m = 1 := by
  unfold fairGridWeight
  rw [← Fintype.prod_sum (fun t (_ : Fin (m t) → Bool) => fairSampleWeight (m t))]
  apply Finset.prod_eq_one
  intro t _
  have he : ∑ w : (Fin (m t) → Bool), fairSampleWeight (m t) = ∑ k, fairCountMass (m t) k := by
    simp only [fairCountMass_eq_sum]
    rw [Finset.sum_comm]
    simp
  rw [he, fairCountMass_sum]

private def gridCounts (w : FairGrid m) (t : Fin T) : Fin (m t + 1) := binaryCount (w t)

private theorem pushMass_observedFairCounts (a : FixedResidualRule m)
    (f : FairGrid m → ℝ) (k : (t : Fin T) → Fin (m t + 1)) :
    pushMass (observedFairCounts a) f k =
      pushMass gridCounts (fun w => f ((orientFairGridEquiv a).symm w)) k := by
  classical
  unfold pushMass
  apply Fintype.sum_equiv (orientFairGridEquiv a)
  intro w
  dsimp only
  rw [Equiv.symm_apply_apply]
  rfl

theorem observedFairCounts_mass (a : FixedResidualRule m)
    (k : (t : Fin T) → Fin (m t + 1)) :
    pushMass (observedFairCounts a) (fun _ => fairGridWeight m) k =
      independentWeight (fun t => fairCountMass (m t)) k := by
  classical
  rw [pushMass_observedFairCounts]
  unfold pushMass independentWeight
  simp only [fairCountMass_eq_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : gridCounts w = k
  · have he (t : Fin T) : binaryCount (w t) = k t := congrFun h t
    simp only [h, ite_true, he, fairGridWeight]
  · have he : ∃ t, binaryCount (w t) ≠ k t := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨t, ht⟩ := he
    simp only [h, ite_false]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

private theorem observedFairCounts_signal (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (f : Row T → ℝ) :
    fiberSignal (observedFairCounts a) (fun _ => fairGridWeight m) (fun w => f (fun t => w t (i t))) k =
      markedFiberAverage a i k f := by
  classical
  unfold fiberSignal
  rw [pushMass_observedFairCounts, pushMass_observedFairCounts]
  unfold markedFiberAverage fairFiberAverage pushMass
  let c := fairGridWeight m
  let z (w : FairGrid m) := f (selectedMaskRow a i w)
  let F := Finset.univ.filter (fun w : FairGrid m => gridCounts w = k)
  have hn :
      (∑ w, @ite ℝ (gridCounts w = k) (Classical.propDecidable _) (c * z w) 0) =
        c * ∑ w ∈ F, z w := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : gridCounts w = k <;> simp [hw]
  have hd :
      (∑ w, @ite ℝ (gridCounts w = k) (Classical.propDecidable _) c 0) =
        c * ∑ _ ∈ F, 1 := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : gridCounts w = k <;> simp [hw]
  change (∑ w, @ite ℝ (gridCounts w = k) (Classical.propDecidable _) (c * z w) 0) /
      (∑ w, @ite ℝ (gridCounts w = k) (Classical.propDecidable _) c 0) = _
  rw [hn, hd, mul_div_mul_left _ _ (fairGridWeight_pos m).ne']
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    have he : (fun t => binaryCount (w t)) = gridCounts w := rfl
    by_cases hw : gridCounts w = k <;> simp [he, hw, z]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    have he : (fun t => binaryCount (w t)) = gridCounts w := rfl
    by_cases hw : gridCounts w = k <;> simp [he, hw]

set_option maxHeartbeats 700000 in
theorem fixedResidual_counts_TV (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (f g : Row T → ℝ) :
    TV (pushMass (observedFairCounts a) (fun w => fairGridWeight m * f (fun t => w t (i t))))
      (pushMass (observedFairCounts a) (fun w => fairGridWeight m * g (fun t => w t (i t)))) ≤
      Real.sqrt (∑ I, (walshCoeff (fun u => f u - g u) I)^2 * ∏ t ∈ I, 1 / (m t : ℝ)) / 2 := by
  have hm (t : Fin T) : 0 < m t := (i t).isLt.pos
  let s (t : Fin T) (k : (t : Fin T) → Fin (m t + 1)) := selectedRawSigns a i k t
  have hs (t : Fin T) (k : (t : Fin T) → Fin (m t + 1)) : (s t k)^2 = 1 := by
    dsimp [s, selectedRawSigns]
    cases a.raw t (integerPrefix (recoverOffsets a.offset (fiberIntegers k)) t) (i t) <;>
      norm_num [sign]
  let prob := fun t => fairCountMass (m t)
  let F (w : FairGrid m) := f (fun t => w t (i t))
  let G (w : FairGrid m) := g (fun t => w t (i t))
  let c (_ : FairGrid m) := fairGridWeight m
  let obs := observedFairCounts a
  let d := fun I => walshCoeff (fun u => f u - g u) I
  have hz (k : (t : Fin T) → Fin (m t + 1)) :
      fiberSignal obs c (fun w => F w - G w) k =
        ∑ I, d I * predictableMonomial s (fun t => fairCountMean (m t)) I k := by
    exact (observedFairCounts_signal a i k (fun u => f u - g u)).trans
      (markedFiberAverage_fourier a i k (fun u => f u - g u))
  have hp (k : (t : Fin T) → Fin (m t + 1)) :
      pushMass obs c k = independentWeight prob k := observedFairCounts_mass a k
  have hmom := predictablePolynomial_second_moment prob s (fun t => fairCountMean (m t))
    hs (fun t => fairCountMass_sum (m t))
    (selectedRawSigns_predictable a i) (fun t => fairCountMean_first (hm t)) d
  have hs₂ (t : Fin T) : ∑ a, prob t a * (fairCountMean (m t) a)^2 = 1 / (m t : ℝ) :=
    fairCountMean_second (hm t)
  simp only [hs₂] at hmom
  have htv := TV_reweighted_pushMass_le obs c F G
    (fun _ => (fairGridWeight_pos m).le) (fairGridWeight_sum m)
  rw [show (∑ k, pushMass obs c k * (fiberSignal obs c (fun w => F w - G w) k)^2) =
      ∑ I, (d I)^2 * ∏ t ∈ I, 1 / (m t : ℝ) by simpa only [hp, hz] using hmom] at htv
  exact htv

end Paper
