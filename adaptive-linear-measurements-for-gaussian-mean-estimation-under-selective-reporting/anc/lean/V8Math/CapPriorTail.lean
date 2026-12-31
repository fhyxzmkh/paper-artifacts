import V8Math.CapIntegrated
import V8Math.CapReduction

open Real MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace V8.RealModel
noncomputable section

/-- A Gaussian location prior with a bounded extra displacement. -/
def priorLocation (a z : ℝ) := z/10 + a

def priorTailEnvelope (z : ℝ) :=
  4 * Real.exp (-49) * (Real.exp (10*z - 10^2/2) + Real.exp ((-10)*z - (-10)^2/2))

theorem priorTailEnvelope_pos (z : ℝ) : 0 < priorTailEnvelope z := by
  unfold priorTailEnvelope
  positivity

theorem priorTailEnvelope_cost :
    Integrable priorTailEnvelope standardG ∧
    (∫ z, priorTailEnvelope z ∂standardG) ≤ 1/10^18 := by
  obtain ⟨hp,ep⟩ := standardG_tilt 10
  obtain ⟨hn,en⟩ := standardG_tilt (-10)
  refine ⟨(hp.add hn).const_mul (4 * Real.exp (-49)),?_⟩
  unfold priorTailEnvelope
  rw [integral_const_mul,integral_add hp hn,ep,en,Real.exp_neg]
  have h : (2.7:ℝ)^49 ≤ Real.exp 49 := by
    calc
      _ ≤ (Real.exp 1)^49 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) 49
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hh : 0 < Real.exp 49 := Real.exp_pos _
  field_simp
  linarith only [h]

theorem prior_tail_outer {a z : ℝ} (ha : |a| ≤ 0.008)
    (hz : priorLocation a z ∉ Icc (-1:ℝ) 1) :
    9.9 ≤ |z| := by
  by_contra! h
  apply hz
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hz1,hz2⟩ := abs_lt.mp h
  unfold priorLocation
  exact ⟨by linarith,by linarith⟩

theorem prior_tail_loss {a z d : ℝ} (ha : |a| ≤ 0.008) (hd : d ∈ Icc (-1:ℝ) 1)
    (hz : priorLocation a z ∉ Icc (-1:ℝ) 1) :
    (d-priorLocation a z)^2 ≤ priorTailEnvelope z := by
  have h := prior_tail_outer ha hz
  have hb : |d-priorLocation a z| ≤ 1.008+|z|/10 := by
    have h1 := abs_sub d (priorLocation a z)
    have h2 := abs_add_le (z/10) a
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)] at h2
    unfold priorLocation at *
    linarith only [h1,h2,ha,abs_le.mpr hd]
  have hh : |d-priorLocation a z| ≤ 2*Real.exp (|z|-9.9) := by
    linarith only [hb, h,Real.add_one_le_exp (|z|-9.9)]
  have ht : (d-priorLocation a z)^2 ≤
      4*Real.exp (-49)*Real.exp (10*|z| - 10^2/2) := by
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
    rw [mul_pow,← Real.exp_natCast_mul,mul_assoc,← Real.exp_add]
    norm_num
    linarith
  apply ht.trans
  unfold priorTailEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 z with hp|hn
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hn,show 10 * -z - 10^2/2 = (-10)*z - (-10)^2/2 by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem cap_shift_size {x : ℝ} (hx : 0 < x) (he : x ≤ 0.01)
    {s : ℝ} (hs : |s| ≤ 1) : |s*(capBiasUnit*x)| ≤ 0.008 := by
  have hb : capBiasUnit ≤ 0.8 := by
    nlinarith only [biasUnit_bounds.2.1,sq_nonneg (capBiasUnit-0.8)]
  rw [abs_mul,abs_of_pos (mul_pos biasUnit_pos hx)]
  have t := mul_le_mul hb he hx.le (by norm_num)
  have u := mul_le_mul hs t (mul_pos biasUnit_pos hx).le (by norm_num)
  exact u.trans (by norm_num)

variable {ι κ : Type} [Fintype ι]

def shiftedLoss (seed : QuerySeed) (d : LinearPlan ι κ seed.space) (a : ℝ)
    (law : ℝ → Measure ℝ) (z : ℝ) :=
  ∫ r, (planOutput d r - priorLocation a z)^2 ∂planLaw ι seed (law z)

theorem shiftedLoss_le {x a : ℝ} (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    (hx : 0 ≤ x) (ha : |a| ≤ 0.008) (law : ℝ → Measure ℝ)
    (hlaw : ∀ z, InBand (priorLocation a z) x (law z)) (z : ℝ) :
    shiftedLoss seed d a law z ≤ sSup (planLosses seed d x) + priorTailEnvelope z := by
  obtain ⟨u,hu⟩ := planLosses_nonempty seed d hx
  have hpos : 0 ≤ sSup (planLosses seed d x) :=
    (planLosses_range seed d x hu).1.trans (le_csSup (bddAbove_Icc.mono (planLosses_range seed d x)) hu)
  by_cases hz : priorLocation a z ∈ Icc (-1:ℝ) 1
  · apply le_add_of_le_of_nonneg _ (priorTailEnvelope_pos z).le
    exact le_csSup (bddAbove_Icc.mono (planLosses_range seed d x))
      ⟨priorLocation a z,hz,law z,hlaw z,rfl⟩
  · apply le_add_of_nonneg_of_le hpos
    let _ : IsProbabilityMeasure (law z) := (hlaw z).1
    have hpt : ∀ r, (planOutput d r - priorLocation a z)^2 ≤ priorTailEnvelope z :=
      fun r => prior_tail_loss ha (clipLocation_mem _) hz
    have hi : Integrable (fun r => (planOutput d r - priorLocation a z)^2)
        (planLaw ι seed (law z)) := by
      apply Integrable.of_bound
        (((planOutput_meas d).sub measurable_const).pow_const 2).aestronglyMeasurable
        (priorTailEnvelope z)
      exact ae_of_all _ fun r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hpt r
    simpa [shiftedLoss] using integral_mono hi (integrable_const _) hpt

/-- Integrate the untruncated prior risk. Outside the parameter interval we
    pay a single tail bound for all designs and all laws in the bands. -/
theorem shiftedLoss_prior {x a : ℝ} (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    (hx : 0 ≤ x) (ha : |a| ≤ 0.008) (law : ℝ → Measure ℝ)
    (hlaw : ∀ z, InBand (priorLocation a z) x (law z))
    (hm : AEStronglyMeasurable (shiftedLoss seed d a law) standardG) :
    Integrable (shiftedLoss seed d a law) standardG ∧
    (∫ z, shiftedLoss seed d a law z ∂standardG) ≤ sSup (planLosses seed d x) + 1/10^18 := by
  have ht := priorTailEnvelope_cost
  have h := shiftedLoss_le seed d hx ha law hlaw
  have hu := (integrable_const (μ := standardG) (sSup (planLosses seed d x))).add ht.1
  have hi : Integrable (shiftedLoss seed d a law) standardG := by
    apply hu.mono' hm
    apply ae_of_all
    intro z
    have he : 0 ≤ shiftedLoss seed d a law z := integral_nonneg (fun _ => sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg he]
    exact h z
  refine ⟨hi,(integral_mono hi hu h).trans ?_⟩
  rw [integral_add' (integrable_const _) ht.1,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl ht.2

end
end V8.RealModel
