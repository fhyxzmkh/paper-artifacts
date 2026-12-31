import Readout12.Protocol
import Readout12.QuantizerMoments

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel.Readout12
noncomputable section

/-- With shared half-width R, a row intended for half-width r is multiplied
    by R/r. The same code can then be decoded on the intended grid. -/
theorem readout_encode_commonRow {I : Type} [Fintype I] {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (w x : I → ℝ) (u : ℝ) :
    encode R (rowRead (fun i => (R/r)*w i) x) u = encode r (rowRead w x) u := by
  have he : rowRead (fun i => (R/r)*w i) x = (R/r)*rowRead w x := by
    simp only [rowRead, Finset.mul_sum, mul_assoc]
  rw [he]
  have h := encode_scale (div_pos hR hr) r (rowRead w x) u
  rwa [div_mul_cancel₀ _ hr.ne'] at h

variable {n k : ℕ}

theorem readout_frontLeverage_upper (D : Fin k → ℝ) (j : Fin k)
    (h : 213 ≤ signedWeightEnergy D) :
    0.497 + signedWeight 2 0.497 (D j)^2/(2*signedWeightEnergy D) ≤
      0.497 + 2/(213*π) := by
  have hn := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _))).mpr
    (signedWeight_bound (d := 2) (p := 0.497) (by constructor <;> norm_num) (D j))
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show capBiasUnit^2 = 2/π by unfold capBiasUnit; exact Real.sq_sqrt (by positivity)] at hn
  have hp : 0 < (2:ℝ)/(213*π) := by positivity
  apply add_le_add_right
  apply (div_le_iff₀ (show 0 < 2*signedWeightEnergy D by linarith)).2
  calc
    _ ≤ 2/π*2 := hn
    _ = (2/(213*π))*(2*213) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp.le

theorem readout_frontLeverage_cap : (0.497:ℝ) + 2/(213*π) < 1/2 := by
  have hn : (2:ℝ)/(213*π) < 0.003 := by
    rw [div_lt_iff₀ (by positivity : 0 < (213:ℝ)*π)]
    linarith only [Real.pi_gt_d20]
  linarith

def readoutSlotRange (j : SignedSlot k) : ℝ :=
  j.elim 1.05 (fun first => first.elim 1.05 (fun _ => 8))

def sharedRangeRows (R : ℝ) (n : ℕ) (D : Fin k → ℝ)
    (j : SignedSlot k) (i : SignedSite n k) : ℝ :=
  (R/readoutSlotRange j) * readoutRows n D j i

theorem readout_rowScale_sameSpace {I J : Type} [Fintype I] [Fintype J]
    (B : J → I → ℝ) (c : J → ℝ) (hc : ∀ j, c j ≠ 0) :
    SameRowSpace (fun j i => c j * B j i) B := by
  unfold SameRowSpace
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun j => w j * c j, ?_⟩
    funext i
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · rintro ⟨w, rfl⟩
    refine ⟨fun j => w j / c j, ?_⟩
    funext i
    unfold rowMix
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, div_mul_cancel₀ _ (hc j)]

theorem activeReadoutRows_sameSpace (hn : 0 < n) (hk : 0 < k) (D : Fin k → ℝ)
    (ht : 213 ≤ signedWeightEnergy D) :
    SameRowSpace (readoutRows n D) (fun j : SignedSlot k =>
      j.elim (signedNormalizedRow n D) (signedFirstRows n k)) := by
  let c : SignedSlot k → ℝ :=
    fun j => j.elim (readoutLastScale D) (readoutFirstScale n)
  have he : readoutRows n D =
      fun j i => c j * (j.elim (signedNormalizedRow n D) (signedFirstRows n k)) i := by
    funext j i
    cases j <;> simp [readoutRows, c, ht, readoutLastRow, readoutFirstRow]
  rw [he]
  apply readout_rowScale_sameSpace
  intro j
  cases j with
  | none =>
    change readoutLastScale D ≠ 0
    exact div_ne_zero (Real.sqrt_pos_of_pos (lt_of_lt_of_le (by norm_num) ht)).ne'
      (by exact_mod_cast hk.ne')
  | some j =>
    cases j with
    | none =>
      change (√(n:ℝ))⁻¹ ≠ 0
      exact inv_ne_zero (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'
    | some j =>
      change (1:ℝ) ≠ 0
      norm_num

theorem sharedRangeRows_sameSpace {R : ℝ} (hR : 0 < R) (D : Fin k → ℝ) :
    SameRowSpace (sharedRangeRows R n D) (readoutRows n D) := by
  apply readout_rowScale_sameSpace
  intro j
  refine div_ne_zero hR.ne' ?_
  cases j with
  | none => norm_num [readoutSlotRange]
  | some j => cases j <;> norm_num [readoutSlotRange]

theorem sharedRangeRows_halfCap (hn : 2 ≤ n) (R : ℝ) (D : Fin k → ℝ) :
    HalfCap (sharedRangeRows R n D) :=
  signed_cap_scale (readout_rows_halfCap hn D) (fun j => R/readoutSlotRange j)

def sharedRangeFirstCodes (R : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) : ReadoutFirst k :=
  fun j => encode R (rowRead (fun i => (R/readoutSlotRange (some j))*readoutFirstRow n k j i) x)
    (j.elim s.1.2 (fun i => s.1.1 i))

theorem sharedRangeFirstCodes_eq (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    sharedRangeFirstCodes R s x = readoutFirstCodes s x := by
  funext j
  cases j with
  | none =>
    change encode R (rowRead (fun i => (R/1.05)*readoutFirstRow n k none i) x) s.1.2 =
      encode 1.05 (signedSamplePilot x) s.1.2
    rw [readout_encode_commonRow (r:=1.05) (by norm_num) hR, readout_pilot_eq hn]
  | some j =>
    change encode R (rowRead (fun i => (R/8)*readoutFirstRow n k (some j) i) x) (s.1.1 j) =
      encode 8 (signedGroupContrast x j) (s.1.1 j)
    rw [readout_encode_commonRow (r:=8) (by norm_num) hR, readout_contrast_eq]

def sharedRangeLastCode (R : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) : Option (Fin 4096) :=
  let D := readoutDevice.decodedContrasts (sharedRangeFirstCodes R s x)
  if 213 ≤ signedWeightEnergy D then
    some (encode R (rowRead (sharedRangeRows R n D none) x) s.2)
  else none

theorem sharedRangeLastCode_eq (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    sharedRangeLastCode R s x = readoutLastCode s x := by
  unfold sharedRangeLastCode
  rw [sharedRangeFirstCodes_eq hn hR]
  let D := readoutDevice.decodedContrasts (readoutFirstCodes s x)
  have h := readout_encode_commonRow (r:=1.05) (R:=R) (by norm_num) hR
    (readoutRows n D none) x s.2
  change (if 213 ≤ signedWeightEnergy D then
    some (encode R (rowRead (fun i => (R/1.05)*readoutRows n D none i) x) s.2)
    else none) = _
  calc
    _ = (if 213 ≤ signedWeightEnergy D then
      some (encode 1.05 (rowRead (readoutRows n D none) x) s.2) else none) := by rw [h]
    _ = _ := rfl

theorem sharedRangeOutput_eq (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    clipLocation (readoutDevice.decodeTrace a
      (sharedRangeFirstCodes R s x) (sharedRangeLastCode R s x)) =
      readoutHardwareOutput a s x := by
  rw [sharedRangeFirstCodes_eq hn hR, sharedRangeLastCode_eq hn hR, readoutHardware_usesCodes]

end
end V8.RealModel.Readout12
