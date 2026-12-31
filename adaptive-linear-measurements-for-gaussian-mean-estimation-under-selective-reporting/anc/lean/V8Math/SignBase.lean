import V8Math.CapPriorTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Sign at the possible jump is defined to be zero. -/
def signStep (y : ℝ) : ℝ := if 0 < y then 1 else if y < 0 then -1 else 0

theorem signStep_meas : Measurable signStep :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

theorem signStep_bound (y : ℝ) : |signStep y| ≤ 1 := by
  unfold signStep
  split_ifs <;> norm_num

theorem signStep_odd (y : ℝ) : signStep (-y) = - signStep y := by
  unfold signStep
  split_ifs <;> norm_num <;> linarith

theorem integral_odd_standardG {f : ℝ → ℝ} (hm : Measurable f)
    (ho : ∀ y, f (-y) = -f y) : (∫ y, f y ∂standardG) = 0 := by
  have h := integral_map (μ := standardG) (φ := fun y : ℝ => -y)
    measurable_neg.aemeasurable hm.aestronglyMeasurable
  have he : standardG.map (fun y : ℝ => -y) = standardG := by
    simp [standardG,gaussianReal_map_neg]
  rw [he] at h
  simp_rw [ho,integral_neg] at h
  linarith

theorem signStep_integral : (∫ y, signStep y ∂standardG) = 0 :=
  integral_odd_standardG signStep_meas signStep_odd

theorem signStep_integrable : Integrable signStep standardG :=
  Integrable.of_bound signStep_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact signStep_bound x)

theorem capBiasUnit_density : 2 * phi 0 = capBiasUnit := by
  have h : 0 < 2 * π := by positivity
  have hp := Real.sq_sqrt h.le
  have hq : (2*phi 0)^2 = capBiasUnit^2 := by
    rw [phi_eq,capBiasUnit,Real.sq_sqrt (by positivity)]
    rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div, Real.exp_zero, mul_one,
      mul_pow,inv_pow,hp]
    field_simp
  exact (sq_eq_sq₀ (by have := phi_pos 0; positivity) biasUnit_pos.le).mp hq

theorem standardG_pos_moment :
    (∫ y in Ioi (0:ℝ), y ∂standardG) = phi 0 := by
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt phi (-(t*phi t)) t := fun t _ => dphi t
  have hn : ∀ t ∈ Ioi (0:ℝ), -(t*phi t) ≤ 0 :=
    fun t ht => neg_nonpos.mpr (mul_nonneg (le_of_lt ht) (phi_pos t).le)
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn phi_limit
  rw [integral_neg] at hi
  rw [← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have eq (x : ℝ) : gaussianPDFReal 0 1 x • (Ioi (0:ℝ)).indicator (fun z => z) x =
      (Ioi (0:ℝ)).indicator (fun t => t * phi t) x := by
    rw [smul_eq_mul]
    by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [hx,phi,mul_comm]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioi]
  linarith

theorem signStep_first : (∫ y, y*signStep y ∂standardG) = capBiasUnit := by
  have eq (x : ℝ) : x*signStep x =
      2 * (Ioi (0:ℝ)).indicator (fun z => z) x - x := by
    rcases lt_trichotomy x 0 with h|h|h
    · simp [signStep,not_lt.mpr h.le,h]
    · simp [h]
    · simp [signStep,h]; ring
  have h := standardG_memLp.integrable (by norm_num : (1:ENNReal) ≤ 2)
  simp_rw [eq]
  rw [integral_sub ((h.indicator measurableSet_Ioi).const_mul 2) h,
      integral_const_mul,integral_indicator measurableSet_Ioi,standardG_pos_moment,
      integral_id_gaussianReal,sub_zero,capBiasUnit_density]

theorem signStep_second : (∫ y, y^2*signStep y ∂standardG) = 0 := by
  apply integral_odd_standardG ((measurable_id.pow_const 2).mul signStep_meas)
  intro y
  change (-y)^2 * signStep (-y) = -(y^2 * signStep y)
  rw [neg_sq,signStep_odd,mul_neg]

def signWeight (t y : ℝ) := 1 - t*signStep y

theorem signWeight_meas (t : ℝ) : Measurable (signWeight t) :=
  measurable_const.sub (signStep_meas.const_mul _)

theorem signWeight_bound {t ε : ℝ} (ht : |t| ≤ ε) (x : ℝ) :
    signWeight t x ∈ Icc (1-ε) (1+ε) := by
  have hb : |t * signStep x| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (signStep_bound x)).trans ht
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  unfold signWeight
  exact ⟨by linarith,by linarith⟩

theorem signWeight_nonneg {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) : 0 ≤ signWeight t y := by
  simpa using (signWeight_bound ht y).1

theorem signWeight_integrable (t : ℝ) : Integrable (signWeight t) standardG :=
  (integrable_const 1).sub (signStep_integrable.const_mul t)

theorem signWeight_mass (t : ℝ) : (∫ x, signWeight t x ∂standardG) = 1 := by
  unfold signWeight
  rw [integral_sub (integrable_const _) (signStep_integrable.const_mul _),integral_const_mul,
    signStep_integral,integral_const,probReal_univ,one_smul]
  ring

def signBase (t : ℝ) := standardG.withDensity (fun y => ENNReal.ofReal (signWeight t y))

theorem signBase_prob {t : ℝ} (ht : |t| ≤ 1) : IsProbabilityMeasure (signBase t) := by
  constructor
  unfold signBase
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (signWeight_integrable t)
      (ae_of_all _ (signWeight_nonneg ht)),signWeight_mass,ENNReal.ofReal_one]

theorem signBase_inBand {t ε : ℝ} (ht : |t| ≤ ε) (he : ε ≤ 1) :
    InBand 0 ε (signBase t) :=
  ⟨signBase_prob (ht.trans he),signWeight t,signWeight_meas t,
    ae_of_all _ (signWeight_bound ht),rfl⟩

end
end V8.RealModel
