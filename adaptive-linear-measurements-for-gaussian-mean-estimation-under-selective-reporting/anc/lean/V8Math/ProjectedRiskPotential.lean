import V8Math.ProjectedLogRatio
import V8Math.BridgeSplit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace V8.RealModel.TailBridge
noncomputable section

private def projectedShiftClip (a : ℝ) := max (-1) (min 1 a)

private theorem projected_shift_clip_eq {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) :
    projectedShiftClip a = a := by
  simp only [projectedShiftClip,min_eq_right ha.2,max_eq_right ha.1]

private theorem projected_shift_clip_bound (a : ℝ) : |projectedShiftClip a| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem projected_shift_clip_odd (a : ℝ) : projectedShiftClip (-a) = -projectedShiftClip a := by
  rcases le_total a (-1) with h | h
  · have h₁ : a ≤ 1 := h.trans (by norm_num)
    have h₂ : 1 ≤ -a := by linarith only [h]
    simp only [projectedShiftClip,min_eq_left h₂,min_eq_right h₁,max_eq_right
      (by norm_num : (-1:ℝ) ≤ 1),max_eq_left h,neg_neg]
  rcases le_total 1 a with h' | h'
  · have h₁ : -a ≤ -1 := by linarith only [h']
    have h₂ : -a ≤ 1 := h₁.trans (by norm_num)
    simp only [projectedShiftClip,min_eq_left h',min_eq_right h₂,max_eq_left h₁,max_eq_right
      (by norm_num : (-1:ℝ) ≤ 1)]
  · rw [projected_shift_clip_eq ⟨by linarith only [h'],by linarith only [h]⟩,
      projected_shift_clip_eq ⟨h,h'⟩]

/-- The shift in the centered score sum, extended continuously outside the path interval. -/
def projectedRiskShift (b : TailBridge) (m : ℕ) (a : ℝ) :=
  (m:ℝ) * ∫ x, b.projectedLogRatio x * b.pdf (projectedShiftClip a) x

/-- Scalar normalizer in the projected gain and kernel. -/
def projectedRiskPotential (b : TailBridge) (m : ℕ) (a : ℝ) :=
  -(∫ t in a..1, b.projectedRiskShift m t)

variable {b : TailBridge} {l : ℝ} (hs : b.Safe l)
include hs

private theorem Safe.projected_log_density_envelope :
    ∃ K, ∀ a, |a| ≤ 2 → DecayBound K (fun x => b.projectedLogRatio x * b.pdf a x) := by
  obtain ⟨C, hC, hℓ⟩ := hs.projected_log_ratio_growth
  obtain ⟨J, hJ, hpair⟩ := b.uniform_pair
  refine ⟨expBudget ((1+1)*(C*b.c*J)) (2*b.h+1+1), fun a ha x => ?_⟩
  unfold pdf rel
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos b.cp,abs_of_pos (phi_pos x)]
  have hw : |b.weight a x| ≤ J*exp ((2*b.h+1)*|x|) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hpair a ha x)
  have h := mul_le_mul (hℓ x) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw b.cp.le) (phi_pos x).le)
    (mul_nonneg (mul_nonneg b.cp.le (abs_nonneg _)) (phi_pos x).le)
    (mul_nonneg hC (by positivity))
  refine h.trans ?_
  convert expBudget_plus (C := C*b.c*J) (p := 2*b.h+1) (h := 1)
    (mul_nonneg (mul_nonneg hC b.cp.le) hJ) zero_le_one x using 1
  ring

theorem Safe.projected_log_density_integrable {a : ℝ} (ha : |a| ≤ 2) :
    Integrable (fun x => b.projectedLogRatio x * b.pdf a x) := by
  obtain ⟨K,hK⟩ := hs.projected_log_density_envelope
  exact (hK a ha).int (hs.projected_log_ratio_continuous.measurable.mul (b.pdf_meas a))

theorem Safe.projected_risk_shift_eq {a : ℝ} (ha : |a| ≤ 1) (m : ℕ) :
    b.projectedRiskShift m a = (m:ℝ) * ∫ x, b.projectedLogRatio x ∂b.law a := by
  rw [projectedRiskShift,projected_shift_clip_eq (abs_le.mp ha),
    hs.real_expect ha hs.projected_log_ratio_continuous.measurable]

theorem Safe.projected_risk_shift_continuous (m : ℕ) :
    Continuous (b.projectedRiskShift m) := by
  have hc : Continuous projectedShiftClip := by unfold projectedShiftClip; fun_prop
  obtain ⟨K,hK⟩ := hs.projected_log_density_envelope
  have hp (x : ℝ) : Continuous (fun a => b.pdf a x) :=
    continuous_iff_continuousAt.mpr fun a => (b.flow_deriv x a).continuousAt
  have hg (a : ℝ) : Measurable (fun x => b.projectedLogRatio x * b.pdf (projectedShiftClip a) x) :=
    hs.projected_log_ratio_continuous.measurable.mul (b.pdf_meas _)
  have D : Integrable (fun x : ℝ => K*exp (-|x|)) := falling_exp_int.const_mul _
  have hf : Continuous (fun a => ∫ x, b.projectedLogRatio x * b.pdf (projectedShiftClip a) x) := by
    refine MeasureTheory.continuous_of_dominated (fun a => (hg a).aestronglyMeasurable)
      (fun a => ae_of_all _ (fun x => ?_)) D
      (ae_of_all _ (fun x => (hp x).comp hc |>.const_mul (b.projectedLogRatio x)))
    rw [Real.norm_eq_abs]
    exact hK _ ((projected_shift_clip_bound a).trans (by norm_num)) x
  exact hf.const_mul (m:ℝ)

private theorem Safe.projected_log_density_integral_odd {a : ℝ} (ha : |a| ≤ 2) :
    (∫ x, b.projectedLogRatio x*b.pdf (-a) x) =
      -(∫ x, b.projectedLogRatio x*b.pdf a x) := by
  have h := pair_split (hs.projected_log_density_integrable ha)
  have h' := pair_split (hs.projected_log_density_integrable (a := -a) (by rwa [abs_neg]))
  simp only [hs.projected_log_ratio_odd,b.pdf_neg,neg_neg,neg_mul,integral_neg] at h h'
  linarith only [h,h']

theorem Safe.projected_risk_shift_odd (m : ℕ) (a : ℝ) :
    b.projectedRiskShift m (-a) = -b.projectedRiskShift m a := by
  rw [projectedRiskShift,projectedRiskShift,projected_shift_clip_odd,
    hs.projected_log_density_integral_odd ((projected_shift_clip_bound a).trans (by norm_num)), mul_neg]

theorem Safe.projected_risk_shift_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ b.projectedRiskShift m a := by
  let t := projectedShiftClip a
  have tpos : 0 ≤ t := (le_min zero_le_one ha).trans (le_max_right _ _)
  have ht : |t| ≤ 2 := (projected_shift_clip_bound a).trans (by norm_num)
  have h₁ := hs.projected_log_density_integrable ht
  have h₂ := hs.projected_log_density_integrable (a := -t) (by rwa [abs_neg])
  have hle : (∫ x, b.projectedLogRatio x*b.pdf (-t) x) ≤
      ∫ x, b.projectedLogRatio x*b.pdf t x := by
    refine integral_mono h₂ h₁ fun x => ?_
    rw [← sub_nonneg,← mul_sub]
    exact hs.projected_log_ratio_aligned tpos x
  rw [hs.projected_log_density_integral_odd ht] at hle
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hle])

theorem Safe.projected_risk_potential_deriv (m : ℕ) (a : ℝ) :
    HasDerivAt (b.projectedRiskPotential m) (b.projectedRiskShift m a) a := by
  have h := hs.projected_risk_shift_continuous m
  have hd := intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable a 1)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  convert hd.neg using 1
  · rfl
  · simp only [neg_neg]

omit hs in
theorem projected_risk_potential_one (b : TailBridge) (m : ℕ) :
    b.projectedRiskPotential m 1 = 0 := by
  simp [projectedRiskPotential]

private theorem Safe.projected_risk_shift_reflect_integral (m : ℕ) (a : ℝ) :
    (∫ t in -a..0, b.projectedRiskShift m t) = -(∫ t in (0:ℝ)..a, b.projectedRiskShift m t) := by
  rw [show (0:ℝ) = -0 by norm_num,
    ← intervalIntegral.integral_comp_neg (f := b.projectedRiskShift m) (a := 0) (b := a)]
  simp only [hs.projected_risk_shift_odd,intervalIntegral.integral_neg,neg_zero]

theorem Safe.projected_risk_potential_even (m : ℕ) (a : ℝ) :
    b.projectedRiskPotential m (-a) = b.projectedRiskPotential m a := by
  have h (s t : ℝ) : IntervalIntegrable (b.projectedRiskShift m) volume s t :=
    (hs.projected_risk_shift_continuous m).intervalIntegrable s t
  unfold projectedRiskPotential
  rw [← intervalIntegral.integral_add_adjacent_intervals (h (-a) 0) (h 0 1),
    hs.projected_risk_shift_reflect_integral,
    ← intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a 1)]
  ring

theorem Safe.projected_risk_potential_neg_one (m : ℕ) : b.projectedRiskPotential m (-1) = 0 := by
  rw [hs.projected_risk_potential_even,projected_risk_potential_one]

theorem Safe.projected_risk_potential_nonpos {a : ℝ} (ha : |a| ≤ 1) (m : ℕ) :
    b.projectedRiskPotential m a ≤ 0 := by
  have h (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : b.projectedRiskPotential m t ≤ 0 :=
    neg_nonpos.mpr (intervalIntegral.integral_nonneg ht'
      (fun u hu => hs.projected_risk_shift_nonneg (ht.trans hu.1) m))
  rcases le_total 0 a with g | g
  · exact h a g (abs_le.mp ha).2
  · rw [← hs.projected_risk_potential_even m a]
    exact h (-a) (neg_nonneg.mpr g) (by linarith only [(abs_le.mp ha).1])

theorem Safe.projected_risk_potential_lower {a Y : ℝ} (ha : |a| ≤ 1) (m : ℕ)
    (hY : ∀ t, |t| ≤ 1 → |b.projectedRiskShift m t| ≤ Y) :
    -Y ≤ b.projectedRiskPotential m a - a*b.projectedRiskShift m a := by
  have hc : b.projectedRiskPotential m a = b.projectedRiskPotential m (|a|) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hs.projected_risk_potential_even]
  have hint : (∫ t in |a|..1, b.projectedRiskShift m t) ≤ (1-|a|)*Y := by
    have ht := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) ha
      ((hs.projected_risk_shift_continuous m).intervalIntegrable |a| 1)
      intervalIntegrable_const (fun t ht => (le_abs_self _).trans
        (hY t (by simpa only [abs_of_nonneg ((abs_nonneg a).trans ht.1)] using ht.2)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using ht
  have hpenalty : a*b.projectedRiskShift m a ≤ |a| * Y := calc
    _ ≤ |a*b.projectedRiskShift m a| := le_abs_self _
    _ = |a| * |b.projectedRiskShift m a| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hY a ha) (abs_nonneg a)
  rw [hc,projectedRiskPotential]
  linarith only [hint,hpenalty]

end
end V8.RealModel.TailBridge
