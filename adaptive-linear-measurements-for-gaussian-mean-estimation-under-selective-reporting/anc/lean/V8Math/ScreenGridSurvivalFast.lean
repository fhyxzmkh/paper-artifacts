import V8Math.ScreenGridSurvival
import V8Math.ScreenGridGaussianFast

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000
namespace V8.RealModel
namespace ScreenGrid

open QuadCheck

def fastTailMicros (x : ℤ) : Box := fastQAt (x*10^94)

theorem fastTailMicros_sound (x : ℤ) : (fastTailMicros x).Holds (Q (micros x)) := by
  have h := fastQAt_holds (x*10^94)
  have e : ((x*10^94:ℤ):ℝ)/S = micros x := by
    unfold micros S
    push_cast
    ring
  exact e ▸ h

def fastTailBox (y : ℤ) (j : ℕ) : Box :=
  if j < 6 then fastTailMicros (y+screenOffset j) else 0

theorem fastTailBox_sound (y : ℤ) (j : ℕ) : (fastTailBox y j).Holds (boundedTail y j) := by
  unfold fastTailBox boundedTail
  split_ifs
  · exact fastTailMicros_sound _
  · exact whole_holds 0

private theorem fastBoundedTail_next (y : ℤ) (j : ℕ) :
    boundedTail y (j+1) ≤ boundedTail y j := by
  unfold boundedTail
  split_ifs with ha hb hb
  · apply Q_anti.antitone
    unfold micros
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast Int.add_le_add_left (screenOffset_next j) y
  · omega
  · exact (Q_pos _).le
  · exact le_rfl

def fastTailWidth (y : ℤ) (j : ℕ) : ℕ := ((fastTailBox y j - fastTailBox y (j+1)).lo).toNat

private theorem fastLower_toNat {a : Box} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) :
    (a.lo.toNat:ℝ) ≤ x*S := by
  by_cases ha : 0 ≤ a.lo
  · have he : ((a.lo.toNat:ℕ):ℤ) = a.lo := Int.toNat_of_nonneg ha
    exact (show (a.lo.toNat:ℝ)=(a.lo:ℝ) by exact_mod_cast he).trans_le h.1
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge ha),Nat.cast_zero]
    exact mul_nonneg hx grid_pos.le

theorem fastTailWidth_sound (y : ℤ) (j : ℕ) :
    (fastTailWidth y j:ℝ)/(S:ℝ) ≤ boundedTail y j-boundedTail y (j+1) :=
  (div_le_iff₀ grid_pos).mpr (fastLower_toNat
    ((fastTailBox_sound y j).sub (fastTailBox_sound y (j+1))) (sub_nonneg.mpr (fastBoundedTail_next y j)))

def fastGateBox (y : ℤ) : Box := (1:Box)-frac 3 2*fastTailMicros y

def fastGateLowerNumerator (y : ℤ) : ℕ := (fastGateBox y).lo.toNat

private theorem fastGateArg_bounds {y : ℤ} (hy : 0 ≤ y) :
    1-(3:ℝ)/2*Q (micros y) ∈ Icc 0 1 := by
  have hQ : Q (micros y) ≤ 1/2 :=
    (Q_anti.antitone (by unfold micros; exact div_nonneg (by exact_mod_cast hy) (by norm_num))).trans_eq
      rampQ_zero
  exact ⟨by linarith only [hQ],by linarith only [Q_pos (micros y)]⟩

theorem fastGateLower_sound {y : ℤ} (hy : 0 ≤ y) :
    (fastGateLowerNumerator y:ℝ)/(S:ℝ) ≤ 1-(3:ℝ)/2*Q (micros y) := by
  have hB : (fastGateBox y).Holds (1-(3:ℝ)/2*Q (micros y)) :=
    (whole_holds 1).sub ((frac_holds 3 (show 0 < 2 by decide)).mul (fastTailMicros_sound y))
  exact (div_le_iff₀ grid_pos).2 (fastLower_toNat hB (fastGateArg_bounds hy).1)

theorem fastGateLower_le_scale {y : ℤ} (hy : 0 ≤ y) : fastGateLowerNumerator y ≤ S := by
  have h := (fastGateLower_sound hy).trans (fastGateArg_bounds hy).2
  have hr := (div_le_iff₀ grid_pos).1 h
  rw [one_mul] at hr
  exact_mod_cast hr

def fastPairSurvivalLower (r cap : ℕ) (y c : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 6, fastTailWidth y j * gainChord r cap (fastGateLowerNumerator (y+screenOffset j-c)) S

theorem fastPairSurvivalLower_sound {r cap : ℕ} (hr : 0 < r) {y c : ℤ}
    (hy : ∀ j ∈ Finset.range 6, 0 ≤ y+screenOffset j-c) :
    (fastPairSurvivalLower r cap y c:ℝ)/((S:ℝ)*gainScale) ≤ pairSurvivalExpr r cap y c := by
  rw [fastPairSurvivalLower,pairSurvivalExpr,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  let z := y+screenOffset j-c
  have hz : 0 ≤ z := hy j hj
  have h₁ := fastTailWidth_sound y j
  have h₂ := gainChord_lower (cap:=cap) hr S_pos (fastGateLower_le_scale hz)
  have hp₀ : (fastGateLowerNumerator z:ℝ)/(S:ℝ) ∈ Icc 0 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) grid_pos.le,(fastGateLower_sound hz).trans (fastGateArg_bounds hz).2⟩
  have h₃ := gain_monotone r ((cap:ℝ)/r) hp₀ (fastGateArg_bounds hz) (fastGateLower_sound hz)
  rw [Nat.cast_mul,← div_mul_div_comm]
  exact mul_le_mul h₁ (h₂.trans h₃) (by positivity) (sub_nonneg.mpr (fastBoundedTail_next y j))

end ScreenGrid
end V8.RealModel
