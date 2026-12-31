import V8Math.ProjectedGridArithmetic
import V8Math.ScreenGridGaussianFast
import V8Math.WorstOpeningRays

open Real Set MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace V8.RealModel.ScreenGrid
noncomputable section

def openingBracket (c x : ℝ) := Q (c-x)+Q (c+x)

theorem openingBracket_monotone {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (openingBracket c) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hc with rfl|hc'
  · unfold openingBracket
    rw [zero_sub,zero_add,zero_sub,zero_add,standardG_tail_symmetry,standardG_tail_symmetry]
    linarith
  · have h := (WorstOpening.gaussian_window_strictAnti hc').antitoneOn hx hy hxy
    rw [WorstOpening.gaussian_window_formula hc, WorstOpening.gaussian_window_formula hc] at h
    unfold openingBracket
    linarith only [h]

theorem openingIntegrand_cont (c : ℝ) : Continuous (fun x => phi x*openingBracket c x) := by
  have hQ : Continuous Q := continuous_iff_continuousAt.mpr fun x => (dQ x).continuousAt
  exact phi_cont.mul ((hQ.comp (continuous_const.sub continuous_id)).add
    (hQ.comp (continuous_const.add continuous_id)))

def openingSum (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let a : ℝ := (i:ℝ)/1250
    let b : ℝ := ((i+1:ℕ):ℝ)/1250
    openingSum c i+(Q a-Q b)*openingBracket c a

theorem openingSum_lower {c : ℝ} (hc : 0 ≤ c) (i : ℕ) :
    openingSum c i ≤ ∫ x in (0:ℝ)..(i:ℝ)/1250, phi x*openingBracket c x := by
  have hF := openingIntegrand_cont c
  induction i with
  | zero => simp [openingSum]
  | succ i ih =>
    let a : ℝ := (i:ℝ)/1250
    let b : ℝ := ((i+1:ℕ):ℝ)/1250
    have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) (by norm_num)
    have ha : (0:ℝ) ≤ a := by dsimp only [a]; positivity
    have hi : (∫ x in a..b, phi x)=Q a-Q b := by linarith only [Q_add a b]
    have hLocal : (Q a-Q b)*openingBracket c a ≤ ∫ x in a..b, phi x*openingBracket c x := by
      rw [← hi,← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on hab
        ((phi_cont.mul_const _).intervalIntegrable a b) (hF.intervalIntegrable a b)
      intro x hx
      exact mul_le_mul_of_nonneg_left
        (openingBracket_monotone hc (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hx.1)) hx.1)
        (phi_pos x).le
    have hSum := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hF.intervalIntegrable 0 a)
      (hF.intervalIntegrable a b)
    change openingSum c i+(Q a-Q b)*openingBracket c a ≤ ∫ x in (0:ℝ)..b, phi x*openingBracket c x
    exact (add_le_add ih hLocal).trans_eq hSum

open QuadCheck

def openingTail (a : Box) : Box := (fastQAt a.lo).widen (a.hi-a.lo)

theorem openingTail_sound {a : Box} {x : ℝ} (h : a.Holds x) :
    (openingTail a).Holds (Q x) :=
  (fastQAt_holds _).widen ((Q_change _ _).trans h.width)

def openingSumBox (C : ℤ) : ℕ → Box
  | 0 => 0
  | i+1 =>
    let c := frac C 100
    let a := frac (i:ℤ) 1250
    let b := frac ((i+1:ℕ):ℤ) 1250
    openingSumBox C i+(openingTail a-openingTail b)*
      (openingTail (c-a)+openingTail (c+a))

theorem openingSumBox_sound (C : ℤ) (i : ℕ) :
    (openingSumBox C i).Holds (openingSum ((C:ℝ)/100) i) := by
  induction i with
  | zero => exact whole_holds 0
  | succ i ih =>
    have hc := frac_holds C (show 0 < 100 by decide)
    have ha := frac_holds (i:ℤ) (show 0 < 1250 by decide)
    have hb := frac_holds ((i+1:ℕ):ℤ) (show 0 < 1250 by decide)
    have h := ih.add (( (openingTail_sound ha).sub (openingTail_sound hb)).mul
      ((openingTail_sound (hc.sub ha)).add (openingTail_sound (hc.add ha))))
    simpa only [openingSumBox,openingSum,openingBracket,Int.cast_natCast,Nat.cast_ofNat] using h

end
end V8.RealModel.ScreenGrid
