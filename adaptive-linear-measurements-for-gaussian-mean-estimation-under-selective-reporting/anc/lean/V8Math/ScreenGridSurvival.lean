import V8Math.ScreenGridChord

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000
namespace V8.RealModel
namespace ScreenGrid

open QuadCheck

noncomputable def micros (x : ℤ) : ℝ := (x:ℝ)/10^6

def tailMicros (x : ℤ) : Box := QAt (x*10^94)

theorem tailMicros_sound (x : ℤ) : (tailMicros x).Holds (Q (micros x)) := by
  have h := QAt_holds (x*10^94)
  have e : ((x*10^94:ℤ):ℝ)/S = micros x := by
    unfold micros S
    push_cast
    ring
  exact e ▸ h

def screenOffset : ℕ → ℤ
  | 0 => 0
  | 1 => 40000
  | 2 => 90000
  | 3 => 160000
  | 4 => 260000
  | _ => 440000

theorem screenOffset_next (j : ℕ) : screenOffset j ≤ screenOffset (j+1) := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j =>
        cases j with
        | zero => decide
        | succ j =>
          cases j with
          | zero => decide
          | succ j => exact le_rfl

noncomputable def boundedTail (y : ℤ) (j : ℕ) : ℝ :=
  if j < 6 then Q (micros (y+screenOffset j)) else 0

def tailBox (y : ℤ) (j : ℕ) : Box :=
  if j < 6 then tailMicros (y+screenOffset j) else 0

theorem tailBox_sound (y : ℤ) (j : ℕ) : (tailBox y j).Holds (boundedTail y j) := by
  unfold tailBox boundedTail
  split_ifs
  · exact tailMicros_sound _
  · exact whole_holds 0

private theorem boundedTail_next (y : ℤ) (j : ℕ) :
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

def tailWidth (y : ℤ) (j : ℕ) : ℕ := ((tailBox y j - tailBox y (j+1)).lo).toNat

private theorem lower_toNat {a : Box} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) :
    (a.lo.toNat:ℝ) ≤ x*S := by
  by_cases ha : 0 ≤ a.lo
  · have he : ((a.lo.toNat:ℕ):ℤ) = a.lo := Int.toNat_of_nonneg ha
    exact (show (a.lo.toNat:ℝ)=(a.lo:ℝ) by exact_mod_cast he).trans_le h.1
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge ha),Nat.cast_zero]
    exact mul_nonneg hx grid_pos.le

theorem tailWidth_sound (y : ℤ) (j : ℕ) :
    (tailWidth y j:ℝ)/(S:ℝ) ≤ boundedTail y j-boundedTail y (j+1) :=
  (div_le_iff₀ grid_pos).mpr (lower_toNat
    ((tailBox_sound y j).sub (tailBox_sound y (j+1))) (sub_nonneg.mpr (boundedTail_next y j)))

def gateBox (y : ℤ) : Box := (1:Box)-frac 3 2*tailMicros y

def gateLowerNumerator (y : ℤ) : ℕ := (gateBox y).lo.toNat

private theorem gateArg_bounds {y : ℤ} (hy : 0 ≤ y) :
    1-(3:ℝ)/2*Q (micros y) ∈ Icc 0 1 := by
  have hQ : Q (micros y) ≤ 1/2 :=
    (Q_anti.antitone (by unfold micros; exact div_nonneg (by exact_mod_cast hy) (by norm_num))).trans_eq
      rampQ_zero
  exact ⟨by linarith only [hQ],by linarith only [Q_pos (micros y)]⟩

theorem gateLower_sound {y : ℤ} (hy : 0 ≤ y) :
    (gateLowerNumerator y:ℝ)/(S:ℝ) ≤ 1-(3:ℝ)/2*Q (micros y) := by
  have hB : (gateBox y).Holds (1-(3:ℝ)/2*Q (micros y)) :=
    (whole_holds 1).sub ((frac_holds 3 (show 0 < 2 by decide)).mul (tailMicros_sound y))
  exact (div_le_iff₀ grid_pos).2 (lower_toNat hB (gateArg_bounds hy).1)

theorem gateLower_le_scale {y : ℤ} (hy : 0 ≤ y) : gateLowerNumerator y ≤ S := by
  have h := (gateLower_sound hy).trans (gateArg_bounds hy).2
  have hr := (div_le_iff₀ grid_pos).1 h
  rw [one_mul] at hr
  exact_mod_cast hr

def pairSurvivalLower (r cap : ℕ) (y c : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 6, tailWidth y j * gainChord r cap (gateLowerNumerator (y+screenOffset j-c)) S

noncomputable def pairSurvivalExpr (r cap : ℕ) (y c : ℤ) : ℝ :=
  ∑ j ∈ Finset.range 6, (boundedTail y j-boundedTail y (j+1)) *
    gain r ((cap:ℝ)/r) (1-(3:ℝ)/2*Q (micros (y+screenOffset j-c)))

theorem pairSurvivalLower_sound {r cap : ℕ} (hr : 0 < r) {y c : ℤ}
    (hy : ∀ j ∈ Finset.range 6, 0 ≤ y+screenOffset j-c) :
    (pairSurvivalLower r cap y c:ℝ)/((S:ℝ)*gainScale) ≤ pairSurvivalExpr r cap y c := by
  rw [pairSurvivalLower,pairSurvivalExpr,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  let z := y+screenOffset j-c
  have hz : 0 ≤ z := hy j hj
  have h₁ := tailWidth_sound y j
  have h₂ := gainChord_lower (cap:=cap) hr S_pos (gateLower_le_scale hz)
  have hp₀ : (gateLowerNumerator z:ℝ)/(S:ℝ) ∈ Icc 0 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) grid_pos.le,(gateLower_sound hz).trans (gateArg_bounds hz).2⟩
  have h₃ := gain_monotone r ((cap:ℝ)/r) hp₀ (gateArg_bounds hz) (gateLower_sound hz)
  rw [Nat.cast_mul,← div_mul_div_comm]
  exact mul_le_mul h₁ (h₂.trans h₃) (by positivity) (sub_nonneg.mpr (boundedTail_next y j))

end ScreenGrid
end V8.RealModel
