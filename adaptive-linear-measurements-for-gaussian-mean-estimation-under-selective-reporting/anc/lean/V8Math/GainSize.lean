import V8Math.GainSmallShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem raw_score_size (x : ℝ) : |rawSignScore x| ≤ capBiasUnit*|x|+1 := by
  unfold rawSignScore
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos biasUnit_pos]
  exact add_le_add le_rfl (signStep_bound x)

theorem gainMean_size (p : Group3) :
    |gainMean (groupU p)| ≤ capBiasUnit*(|p.1|+|p.2.1|)+2 := by
  rw [gainMean,show √2*capBiasUnit*groupU p = capBiasUnit*(p.1+p.2.1) by
    unfold groupU;field_simp]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos biasUnit_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) biasUnit_pos.le)
  linarith [oddGaussianTail_bound (groupU p)]

theorem gainT_size (p : Group3) :
    |gainT p| ≤ 3+capBiasUnit*(|p.1|+|p.2.1|+|p.2.2|) := by
  unfold gainT
  split
  · apply (abs_add_le _ _).trans
    linarith only [raw_score_size p.1,raw_score_size p.2.1,
      mul_nonneg biasUnit_pos.le (abs_nonneg p.2.2)]
  · apply (abs_add_le _ _).trans
    linarith only [gainMean_size p,raw_score_size p.2.2]

theorem gainT_square_size (p : Group3) :
    gainT p^2 ≤ 36+4*(p.1^2+p.2.1^2+p.2.2^2) := by
  have hs : |gainT p| ≤ 3+(|p.1|+|p.2.1|+|p.2.2|) := (gainT_size p).trans
    (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) biasUnit_bounds.2.2.2))
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h
  linarith only [h,sq_abs p.1,sq_abs p.2.1,sq_abs p.2.2,
    sq_nonneg (3-|p.1|),sq_nonneg (3-|p.2.1|),sq_nonneg (3-|p.2.2|),
    sq_nonneg (|p.1|-|p.2.1|),sq_nonneg (|p.1|-|p.2.2|),sq_nonneg (|p.2.1|-|p.2.2|)]

theorem raw_square_size (x : ℝ) : rawSignScore x^2 ≤ 2+2*x^2 := by
  have hs : |rawSignScore x| ≤ |x|+1 := (raw_score_size x).trans
    (add_le_add (mul_le_of_le_one_left (abs_nonneg _) biasUnit_bounds.2.2.2) le_rfl)
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h
  linarith only [h,sq_abs x,sq_nonneg (|x|-1)]

theorem gainT_lp_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {v : Ω → Group3} (mv : Measurable v)
    (hx : MemLp (fun w => (v w).1) 2 P) (hy : MemLp (fun w => (v w).2.1) 2 P)
    (hz : MemLp (fun w => (v w).2.2) 2 P) :
    MemLp (fun w => gainT (v w)) 2 P := by
  apply (memLp_two_iff_integrable_sq (gainT_meas.comp mv).aestronglyMeasurable).mpr
  have hi : Integrable (fun w => 36+4*((v w).1^2+(v w).2.1^2+(v w).2.2^2)) P :=
    (integrable_const _).add (((hx.integrable_sq.add hy.integrable_sq).add hz.integrable_sq).const_mul _)
  apply hi.mono' ((gainT_meas.comp mv).pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact gainT_square_size _

theorem raw_lp_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {v : Ω → ℝ} (mv : Measurable v) (hv : MemLp v 2 P) :
    MemLp (fun w => rawSignScore (v w)) 2 P := by
  have hs : MemLp (fun x => signStep (v x)) 2 P :=
    MemLp.of_bound (signStep_meas.comp mv).aestronglyMeasurable 1
      (ae_of_all _ fun _ => signStep_bound _)
  exact (hv.const_mul _).sub hs

end
end V8.RealModel
