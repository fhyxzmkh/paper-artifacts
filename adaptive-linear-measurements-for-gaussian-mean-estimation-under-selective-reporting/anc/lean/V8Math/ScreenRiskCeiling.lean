import V8Math.ScreenCertifiedDesign

set_option autoImplicit false
namespace V8.RealModel.ScreenGrid.CheckedDesign

variable {n k r cap threshold : ℕ} (d : ScreenGrid.CheckedDesign n k r cap threshold)

def AboveMillionths (u : ℕ) : Prop :=
  let A := (100*roundedEnvelopeDenominator n k:ℕ)
  let B := (100*widthPenaltyDenominator*k:ℕ)
  let X := d.config.envelope n k
  let D := (101*d.widthPenalty:ℕ)
  (10*u:ℤ)*A*B < X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B

instance (u : ℕ) : Decidable (d.AboveMillionths u) := by
  unfold AboveMillionths
  infer_instance

theorem riskBound_gt_millionths {u : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (h : d.AboveMillionths u) :
    (u:ℝ)/10^6 < d.riskBound := by
  let A := 100*roundedEnvelopeDenominator n k
  let B := 100*widthPenaltyDenominator*k
  let X := d.config.envelope n k
  let D := 101*d.widthPenalty
  have hA : 0 < A := by
    have hPos : 0 < n+1-k := by omega
    have hGrid : 0 < gridDenominator := by decide
    have hScale : 0 < momentScale := by decide
    unfold A roundedEnvelopeDenominator roundedMeanDenominator
    positivity
  have hB : 0 < B := by
    have hW : 0 < widthPenaltyDenominator := by decide
    unfold B
    positivity
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hRA : (100:ℝ)*roundedEnvelopeDenominator n k = A := by
    exact_mod_cast (rfl : 100*roundedEnvelopeDenominator n k = A)
  have hRB : (100:ℝ)*widthPenaltyDenominator*k = B := by
    exact_mod_cast (rfl : 100*widthPenaltyDenominator*k = B)
  have hW' : (widthPenaltyDenominator:ℝ) ≠ 0 := by
    exact_mod_cast (show widthPenaltyDenominator ≠ 0 by decide)
  have hs : (101/100:ℝ)*((d.widthPenalty:ℝ)/widthPenaltyDenominator)/k = (D:ℝ)/B := by
    rw [show (D:ℝ)=101*(d.widthPenalty:ℝ) by simp [D],← hRB]
    field_simp [hW',hK]
  change (u:ℝ)/10^6 < (X:ℝ)/(100*roundedEnvelopeDenominator n k)+_+1/10^7
  rw [hRA,hs]
  have hI : (10*(u:ℝ))*(A:ℝ)*(B:ℝ) <
      (X:ℝ)*(B:ℝ)*10^7+(D:ℝ)*(A:ℝ)*10^7+(A:ℝ)*(B:ℝ) := by
    exact_mod_cast h
  field_simp [hA'.ne',hB'.ne']
  linarith only [hI]

theorem riskBound_ceiling_eq {u : ℕ} (hu : 0 < u) (hk : 0 < k) (hkn : k ≤ n)
    (hAbove : d.AboveMillionths (u-1)) (hBelow : d.BelowMillionths u) :
    ⌈d.riskBound*10^6⌉ = (u:ℤ) := by
  have hLower := d.riskBound_gt_millionths hk hkn hAbove
  have hUpper := d.riskBound_lt_millionths hk hkn hBelow
  rw [Nat.cast_sub (Nat.succ_le_iff.mpr hu),Nat.cast_one] at hLower
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor <;> linarith only [hLower,hUpper]

end V8.RealModel.ScreenGrid.CheckedDesign

