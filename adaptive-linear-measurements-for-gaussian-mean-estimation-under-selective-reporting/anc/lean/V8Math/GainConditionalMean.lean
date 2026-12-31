import V8Math.GainConditionalLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainT_abs_mean : (∫ p, |gainT p| ∂groupG) ≤ √gainInfo := by
  have ha : MemLp (fun p => |gainT p|) 2 groupG := gainT_four.second.abs
  have h := integral_cauchy ha (memLp_const (1:ℝ))
  simp only [one_pow,mul_one,sq_abs,integral_const,probReal_univ,one_smul,Real.sqrt_one,
    gainT_second] at h
  exact (le_abs_self _).trans h

variable {h : ℝ → ℝ} {ε : ℝ}

theorem gainFirst_error (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    |gainFirst ε h t-ε*gainDerivative gainF h| ≤
      14*t^2+42*ε*|t|+(3+ε)*ε^2*(√gainInfo+14*|t|) := by
  have hp := he.1
  have hs : MemLp h 2 standardG := (FourthLp.of_bound hh.uniform hh.meas).second
  have ht := gain_taylor (gain_density hh he) (gain_density_uniform hh he)
    (gainAt_meas t) ((gain_shift_lp (-t)).integrable (by norm_num)) gainT_four.integrable
    (groupTest_meas hh) ⟨3,by norm_num,groupTest_bound hh⟩ hp
    (show 0 ≤ (3+ε)*ε^2 by positivity) (groupTest_bound hh) (gain_density_error hh hp)
  rw [gainT_test hh.meas hs hh.zero] at ht
  have ha := (gain_group_gaussian (-t)).1
  have hb := gainT_translation (-t)
  rw [neg_sq] at ha
  rw [abs_neg] at hb
  refine ht.trans (add_le_add (add_le_add ha ?_) ?_)
  · exact (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ ε*3 by positivity)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (add_le_add gainT_abs_mean hb) (by positivity)

theorem singleFirst_error (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    |singleFirst ε h t-ε*gainDerivative rawSignScore h| ≤ 2*t^2+2*capBiasUnit*ε*|t| := by
  have ht := gain_taylor (shape_density hh he) (hh.weightBound ε)
    (rawSignScore_meas.comp (measurable_id'.add_const (-t)))
    ((gain_single_lp (-t)).integrable (by norm_num)) raw_score_fourLp.integrable
    hh.meas hh.uniform he.1 (le_refl 0) hh.bound (fun x => by simp [shapeWeight])
  simp only [Function.comp_def,zero_mul,add_zero,mul_one] at ht
  have ha := (gain_single_gaussian (-t)).1
  have hb := raw_translation (-t)
  rw [neg_sq] at ha
  rw [abs_neg] at hb
  unfold singleFirst singleAt gainDerivative
  simp only [sub_eq_add_neg]
  exact ht.trans ((add_le_add ha (mul_le_mul_of_nonneg_left hb he.1)).trans_eq (by ring))

end
end V8.RealModel
