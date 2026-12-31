import V8Math.SignedOutput

open Real MeasureTheory Finset
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel.Readout12
noncomputable section

variable {n k : ℕ}

/-- Convert the unit pilot row to an arithmetic mean. Contrasts already have
    the desired scale. -/
def readoutFirstScale (n : ℕ) (j : Option (Fin k)) : ℝ :=
  j.elim (√(n:ℝ))⁻¹ (fun _ => 1)

def readoutFirstRow (n k : ℕ) (j : Option (Fin k)) (i : SignedSite n k) : ℝ :=
  readoutFirstScale n j * signedFirstRows n k j i

/-- Convert the unit weighted row to the arithmetic mean of the weighted totals. -/
def readoutLastScale (D : Fin k → ℝ) : ℝ :=
  √(signedWeightEnergy D)/(k:ℝ)

def readoutLastRow (n : ℕ) (D : Fin k → ℝ) (i : SignedSite n k) : ℝ :=
  readoutLastScale D * signedNormalizedRow n D i

def readoutWeightMean (D : Fin k → ℝ) : ℝ :=
  (∑ j, signedWeight 2 0.497 (D j))/(k:ℝ)

def readoutAverage (D : Fin k → ℝ) (x : SignedSite n k → ℝ) : ℝ :=
  (∑ j, signedWeight 2 0.497 (D j) * signedGroupTotal x j)/(k:ℝ)

def readoutRows (n : ℕ) (D : Fin k → ℝ) (j : SignedSlot k) :
    SignedSite n k → ℝ :=
  j.elim (if 213 ≤ signedWeightEnergy D then readoutLastRow n D else 0)
    (readoutFirstRow n k)

theorem readout_pilot_eq (hn : 0 < n) (x : SignedSite n k → ℝ) :
    rowRead (readoutFirstRow n k none) x = signedSamplePilot x := by
  have hp := signed_pilot_read (y := 0) hn (((), x) : noSeed.space × (SignedSite n k → ℝ))
  change rowRead (signedPilotRow n k) x / √(n:ℝ) = signedSamplePilot x at hp
  calc
    rowRead (readoutFirstRow n k none) x = (√(n:ℝ))⁻¹ * rowRead (signedPilotRow n k) x := by
      change (∑ i, (√(n:ℝ))⁻¹ * signedPilotRow n k i * x i) = _
      rw [rowRead, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = signedSamplePilot x := by simpa [div_eq_mul_inv, mul_comm] using hp

theorem readout_contrast_eq (j : Fin k) (x : SignedSite n k → ℝ) :
    rowRead (readoutFirstRow n k (some j)) x = signedGroupContrast x j := by
  have hd := signed_group_read (y := 0) (((), x) : noSeed.space × (SignedSite n k → ℝ))
  have h := congrFun hd j
  change rowRead (signedGroupRow n k j) x = signedGroupContrast x j at h
  have hr : readoutFirstRow n k (some j) = signedGroupRow n k j := by
    funext i
    simp [readoutFirstRow, readoutFirstScale, signedFirstRows]
  rwa [hr]

theorem readout_last_eq (D : Fin k → ℝ) (hD : 0 < signedWeightEnergy D)
    (x : SignedSite n k → ℝ) :
    rowRead (readoutLastRow n D) x = readoutAverage D x := by
  calc
    _ = readoutLastScale D * rowRead (signedNormalizedRow n D) x := by
      simp only [rowRead, readoutLastRow, Finset.mul_sum, mul_assoc]
    _ = (√(signedWeightEnergy D) * rowRead (signedNormalizedRow n D) x)/(k:ℝ) := by
      unfold readoutLastScale
      ring
    _ = readoutAverage D x := by
      rw [signed_normalized_read hD]
      rfl

theorem readout_last_orthogonal (D : Fin k → ℝ) (j : Option (Fin k)) :
    ∑ i : SignedSite n k, readoutFirstRow n k j i * readoutLastRow n D i = 0 := by
  calc
    _ = (readoutFirstScale n j * readoutLastScale D) *
        (∑ i, signedFirstRows n k j i * signedNormalizedRow n D i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold readoutFirstRow readoutLastRow
      ring
    _ = 0 := by rw [signed_normalized_perp D j, mul_zero]

/-- All decoded records satisfy the same cap, including records arising
    from saturated readouts. The cap uses the actual scaled rows. -/
theorem readout_rows_halfCap (hn : 2 ≤ n) (D : Fin k → ℝ) :
    HalfCap (readoutRows n D) := by
  by_cases ht : 213 ≤ signedWeightEnergy D
  · let c : SignedSlot k → ℝ :=
      fun j => j.elim (readoutLastScale D) (readoutFirstScale n)
    have hh := signed_cap_scale (signed_active_cap hn D ht) c
    have hshape : readoutRows n D =
        fun j i => c j * (j.elim (signedNormalizedRow n D) (signedFirstRows n k)) i := by
      funext j i
      cases j <;> simp [readoutRows, c, ht, readoutLastRow, readoutFirstRow]
    rwa [hshape]
  · let c : SignedSlot k → ℝ :=
      fun j => j.elim 0 (readoutFirstScale n)
    have hh := signed_cap_scale (signed_cap_with_zero (signed_first_cap (k:=k) hn)) c
    have hshape : readoutRows n D =
        fun j i => c j * (j.elim (0 : SignedSite n k → ℝ) (signedFirstRows n k)) i := by
      funext j i
      cases j <;> simp [readoutRows, c, ht, readoutFirstRow]
    rwa [hshape]

end
end V8.RealModel.Readout12
