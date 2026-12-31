import V8Math.ProjectedScoreFourth

open MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 340000

namespace V8.RealModel.TailBridge
noncomputable section

private theorem Safe.projected_score_power_split {b : TailBridge} {l a : ℝ} (hs : b.Safe l)
    (ha : |a| ≤ 1) (n : ℕ) (hi : Integrable (fun x => (b.score a x)^n) (b.law a)) :
    (∫ x, (b.score a x)^n ∂b.law a) =
      (∫ x in Icc (-b.t) b.t, (b.score a x)^n*b.pdf a x)+
        (b.D n a+(-1:ℝ)^n*b.D n (-a)) := by
  have hm := (b.score_meas a).pow_const n
  rw [hs.real_expect ha hm,b.central_split (hs.real_int ha hm hi),hs.score_upper ha n]
  have hneg (x : ℝ) : (b.score a (-x))^n*b.pdf a (-x) =
      (-1:ℝ)^n*((b.score (-a) x)^n*b.pdf (-a) x) := by
    rw [b.score_neg,b.pdf_neg,← neg_one_mul (b.score (-a) x),mul_pow,mul_assoc]
  simp_rw [hneg,integral_const_mul,hs.score_upper (a := -a) (by rwa [abs_neg]) n]

private theorem Safe.projected_score_center_power_abs {b : TailBridge} {l a : ℝ} (hs : b.Safe l)
    (ha : |a| ≤ 1) (n : ℕ) (hi : Integrable (fun x => (b.score a x)^n) (b.law a))
    {R : ℝ} (hR : ∀ x ∈ Icc (-b.t) b.t, |b.score a x| ≤ R) :
    |∫ x in Icc (-b.t) b.t, (b.score a x)^n*b.pdf a x| ≤ R^n := by
  let _ := hs.prob ha
  let Z := Icc (-b.t) b.t
  let G : ℝ → ℝ := Z.indicator (fun x => (b.score a x)^n)
  let F (x : ℝ) := (b.score a x)^n*b.pdf a x
  have mG : Measurable G := ((b.score_meas a).pow_const n).indicator measurableSet_Icc
  have hG : Integrable G (b.law a) := hi.indicator measurableSet_Icc
  have hEq (x : ℝ) : G x*b.pdf a x = Z.indicator F x := by
    by_cases hx : x ∈ Z <;> simp [G,F,hx]
  have hInt : (∫ x, G x ∂b.law a) = ∫ x in Z, F x := by
    rw [hs.real_expect ha mG]
    calc
      _ = ∫ x, Z.indicator F x := integral_congr_ae (ae_of_all _ hEq)
      _ = _ := integral_indicator (show MeasurableSet Z from measurableSet_Icc)
  have hdom (x : ℝ) : |G x| ≤ R^n := by
    change |Z.indicator (fun y => (b.score a y)^n) x| ≤ R^n
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR x hx) n
    · have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR 0 ⟨neg_nonpos.mpr b.tp.le,b.tp.le⟩)
      rw [indicator_of_notMem hx,abs_zero]
      exact pow_nonneg hR₀ _
  have hBound := integral_mono hG.abs (integrable_const (μ := b.law a) (R^n)) hdom
  have hNorm : |∫ x, G x ∂b.law a| ≤ ∫ x, |G x| ∂b.law a := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := b.law a) G
  rw [integral_const,probReal_univ,one_smul] at hBound
  rw [← hInt]
  exact hNorm.trans hBound

/-- The manuscript's uniform bound on the signed third score moment. -/
theorem Safe.projected_score_third_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    |∫ x, b.score a x^3 ∂b.law a| ≤ b.oddD 3 1+(b.dMax+b.kMax*b.t/4)^3 := by
  have hi := (hs.projected_score_fourth_lp ha).int_cube
  have hCenter := hs.projected_score_center_power_abs ha 3 hi (R := b.dMax+b.kMax*b.t/4)
    (fun x hx => by simpa only [div_one] using hs.projected_score_central_bound ha (abs_le.mpr hx))
  rw [hs.projected_score_power_split ha 3 hi]
  norm_num only [show (-1:ℝ)^3 = -1 by norm_num,neg_one_mul,← sub_eq_add_neg]
  have hO : |b.oddD 3 a| ≤ b.oddD 3 1 := (b.oddD_abs 3 a).trans_le (b.oddD_mono 3 ha)
  exact (abs_add_le _ _).trans ((add_le_add hCenter hO).trans_eq (add_comm _ _))

/-- The manuscript's uniform bound on the fourth score moment. -/
theorem Safe.projected_score_fourth_bound {b : TailBridge} (hs : b.Safe 1) {a : ℝ}
    (ha : |a| ≤ 1) :
    (∫ x, b.score a x^4 ∂b.law a) ≤ b.evenD 4 1+(b.dMax+b.kMax*b.t/4)^4 := by
  have hi := (hs.projected_score_fourth_lp ha).int_four
  have hCenter := hs.projected_score_center_power_abs ha 4 hi (R := b.dMax+b.kMax*b.t/4)
    (fun x hx => by simpa only [div_one] using hs.projected_score_central_bound ha (abs_le.mpr hx))
  rw [hs.projected_score_power_split ha 4 hi]
  norm_num only [show (-1:ℝ)^4 = 1 by norm_num,one_mul]
  have hE : b.evenD 4 a ≤ b.evenD 4 1 := b.evenD_high 4 ha
  exact (add_le_add ((le_abs_self _).trans hCenter) hE).trans_eq (add_comm _ _)

end
end V8.RealModel.TailBridge

