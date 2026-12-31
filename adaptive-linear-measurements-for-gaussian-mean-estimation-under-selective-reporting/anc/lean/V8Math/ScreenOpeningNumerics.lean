import V8Math.ScreenOpeningSum
import V8Math.WorstOpeningFormula

open Real Set MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace V8.RealModel.ScreenGrid
noncomputable section

open QuadCheck

def openingProbabilityBox (C : ℤ) (J : ℕ) : Box :=
  let c := frac C 100
  frac 9 2 * openingTail (c.div root)-6*openingSumBox C J

def openingProbabilityProxy (c z : ℝ) :=
  (9:ℝ)/2*Q (c/√2)-6*(∫ x in (0:ℝ)..z, phi x*openingBracket c x)

theorem openingProbabilityBox_upper {C : ℤ} (hc : 0 ≤ C) (J : ℕ) {z : ℝ}
    (hz : (J:ℝ)/1250 ≤ z) :
    openingProbabilityProxy ((C:ℝ)/100) z ≤ ((openingProbabilityBox C J).hi:ℝ)/S := by
  let c : ℝ := (C:ℝ)/100
  have hc₀ : 0 ≤ c := div_nonneg (by exact_mod_cast hc) (by norm_num)
  have hF := openingIntegrand_cont c
  have hI₀ := openingSum_lower hc₀ J
  have hI : openingSum c J ≤ ∫ x in (0:ℝ)..z, phi x*openingBracket c x := by
    apply hI₀.trans
    have hPos : 0 ≤ ∫ x in ((J:ℝ)/1250)..z, phi x*openingBracket c x :=
      intervalIntegral.integral_nonneg hz (fun x _ => mul_nonneg (phi_pos _).le
        (add_nonneg (Q_pos _).le (Q_pos _).le))
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hF.intervalIntegrable 0 ((J:ℝ)/1250))
      (hF.intervalIntegrable ((J:ℝ)/1250) z)
    linarith only [hPos,hAdd]
  have hroot : 0 < root.lo := by decide
  have hCr := (frac_holds C (show 0 < 100 by decide)).div root_holds hroot
  have hi := openingSumBox_sound C J
  have hBox :
      (openingProbabilityBox C J).Holds ((9:ℝ)/2*Q (c/√2)-6*openingSum c J) := by
    have h := ((frac_holds 9 (show 0 < 2 by decide)).mul (openingTail_sound hCr)).sub ((nat_holds 6).mul hi)
    change (frac 9 2 * openingTail ((frac C 100).div root) - Box.whole 6 * openingSumBox C J).Holds
      ((9:ℝ)/2*Q (↑C/100/√2)-6*openingSum (↑C/100) J)
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 6)) _).trans
    ((le_div_iff₀ grid_pos).2 hBox.2)

private theorem opening_integrand_even (c x : ℝ) :
    phi (-x)*openingBracket c (-x) = phi x*openingBracket c x := by
  unfold openingBracket
  rw [WorstOpening.phi_even,sub_neg_eq_add,show c+ -x=c-x from (sub_eq_add_neg c x).symm]
  ring

theorem opening_integral_even (c : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x in Icc (-z) z, phi x*openingBracket c x) =
      2*(∫ x in (0:ℝ)..z, phi x*openingBracket c x) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -z≤z)]
  have hF := openingIntegrand_cont c
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hF.intervalIntegrable (-z) 0)
    (hF.intervalIntegrable 0 z)
  have hEven :
      (∫ x in (0:ℝ)..z, phi x*openingBracket c x) =
        ∫ x in (-z)..(0:ℝ), phi x*openingBracket c x := by
    have hNeg := intervalIntegral.integral_comp_neg (f:=fun x ↦ phi x*openingBracket c x) (a:=0) (b:=z)
    simpa only [opening_integrand_even,neg_zero] using hNeg
  linarith only [h,hEven]

theorem openingProbability_le_proxy {c μ ε : ℝ} (hc : 1.35 ≤ c) (he : ε ≤ 1/2)
    {p : Measure ℝ} (hp : InBand μ ε p) :
    WorstOpening.openingProbability c p ≤ openingProbabilityProxy c WorstOpening.centralRadius := by
  have h := WorstOpening.worst_opening_probability_in_band hc he hp
  have hz : 0 ≤ WorstOpening.centralRadius :=
    (show (0:ℝ)≤0.6744 by norm_num).trans WorstOpening.centralRadius_gt_06744.le
  change WorstOpening.openingProbability c p ≤
    4.5*Q (c/√2)-3*(∫ x in Icc (-WorstOpening.centralRadius) WorstOpening.centralRadius,
      phi x*openingBracket c x) at h
  rw [opening_integral_even c hz] at h
  unfold openingProbabilityProxy
  linarith only [h]

/-- Exact integer comparison in the units of the opening-probability column. -/
def OpeningBoxCheck (C P : ℕ) : Prop :=
  100000*(openingProbabilityBox (C:ℤ) 843).hi < (P:ℤ)*(S:ℤ)

theorem openingBoxCheck_sound {C P : ℕ} (hC : 135 ≤ C) (hP : OpeningBoxCheck C P)
    {μ ε : ℝ} (he : ε ≤ 1/2) {p : Measure ℝ} (hp : InBand μ ε p) :
    WorstOpening.openingProbability ((C:ℝ)/100) p < (P:ℝ)/100000 := by
  have hC' : (135:ℝ) ≤ C := by exact_mod_cast hC
  have hc : (1.35:ℝ) ≤ (C:ℝ)/100 := by linarith only [hC']
  have hz : (843:ℝ)/1250 ≤ WorstOpening.centralRadius := by
    rw [show (843:ℝ)/1250=0.6744 by norm_num]
    exact WorstOpening.centralRadius_gt_06744.le
  have hBox := openingProbabilityBox_upper (C:=(C:ℤ)) (Int.natCast_nonneg C) 843 hz
  rw [Int.cast_natCast] at hBox
  have hNum : (100000:ℝ)*((openingProbabilityBox (C:ℤ) 843).hi:ℝ) < (P:ℝ)*(S:ℝ) := by
    unfold OpeningBoxCheck at hP
    exact_mod_cast hP
  have hFinal : ((openingProbabilityBox (C:ℤ) 843).hi:ℝ)/S < (P:ℝ)/100000 :=
    (div_lt_div_iff₀ grid_pos (by norm_num)).mpr (by linarith only [hNum])
  exact ((openingProbability_le_proxy hc he hp).trans hBox).trans_lt hFinal

end
end V8.RealModel.ScreenGrid
