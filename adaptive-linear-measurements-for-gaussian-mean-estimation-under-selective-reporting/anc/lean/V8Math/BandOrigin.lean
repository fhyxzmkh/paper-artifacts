import V8Math.BandShape

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {μ ε : ℝ} {p : Measure ℝ} {h : ℝ → ℝ}

theorem BandShape.weightBound (hh : BandShape h) (ε : ℝ) : UniformBound (shapeWeight ε h) :=
  (UniformBound.const _).add ((UniformBound.const _).mul hh.uniform)

theorem BandShape.integrable (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Integrable f standardG) : Integrable f (shapeLaw ε h) := by
  rw [shapeLaw,integrable_withDensity_iff (hh.weightMeas ε).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hh.nonneg he x)]
  exact (hh.weightBound ε).mul_integrable (hh.weightMeas ε) hf

theorem BandShape.lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    MemLp (fun x => x) 2 (shapeLaw ε h) :=
  (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
    (hh.integrable he standardG_memLp.integrable_sq)

theorem InBand.shape_zero (hp : InBand 0 ε p) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ h, BandShape h ∧ p = shapeLaw ε h := by
  obtain ⟨hp,w,mw,hw,heq⟩ := hp
  let h := fun x => max (-1) (min 1 ((w x-1)/ε))
  have hm : Measurable h := by unfold h; fun_prop
  have hb (x : ℝ) : |h x| ≤ 1 := by
    unfold h
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hbw : UniformBound h := ⟨1,zero_le_one,hb⟩
  have hi : Integrable h standardG := hbw.integrable hm
  have hw' : w =ᵐ[standardG] shapeWeight ε h := by
    filter_upwards [hw] with x hx
    have ha : -1 ≤ (w x-1)/ε := (le_div_iff₀ he).mpr (by linarith [hx.1])
    have hb' : (w x-1)/ε ≤ 1 := (div_le_iff₀ he).mpr (by linarith [hx.2])
    unfold shapeWeight h
    rw [min_eq_right hb',max_eq_right ha,mul_div_cancel₀ _ he.ne']
    ring
  have hl : p = shapeLaw ε h := by
    rw [heq,shapeLaw]
    exact withDensity_congr_ae (hw'.mono fun x hx => congrArg ENNReal.ofReal hx)
  have hiw : Integrable (shapeWeight ε h) standardG := (integrable_const _).add (hi.const_mul _)
  have hn (x : ℝ) : 0 ≤ shapeWeight ε h x := by
    unfold shapeWeight
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (hb x)).1 he.le]
  have ht := hp.measure_univ
  rw [hl,shapeLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hiw (ae_of_all _ hn),ENNReal.ofReal_eq_one] at ht
  unfold shapeWeight at ht
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at ht
  have hz : (∫ x, h x ∂standardG) = 0 :=
    (mul_eq_zero.mp (show ε * (∫ x, h x ∂standardG) = 0 by linarith)).resolve_left he.ne'
  exact ⟨h,⟨hm,hb,hz⟩,hl⟩

theorem InBand.center_shape (hp : InBand μ ε p) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ h, BandShape h ∧ MeasurePreserving (fun y => y-μ) p (shapeLaw ε h) := by
  have hb := hp.translate (-μ)
  simp only [add_neg_cancel,← sub_eq_add_neg] at hb
  obtain ⟨h,hh,hw⟩ := hb.shape_zero he he'
  exact ⟨h,hh,measurable_id'.sub_const _,hw⟩

end
end V8.RealModel
