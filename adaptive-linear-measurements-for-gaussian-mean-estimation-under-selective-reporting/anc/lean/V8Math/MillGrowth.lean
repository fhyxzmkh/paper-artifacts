import V8Math.MillSpareStep

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem mill_score_growth (x : ℝ) : |millScore x| ≤ 1+capBiasUnit*|x| := by
  rw [millScore,add_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos biasUnit_pos]
  exact add_le_add le_rfl (millRamp_bound _ _)

theorem mill_growth (t x y v : ℝ) :
    |millAt t (x,y,v)| ≤ 3+capBiasUnit*(|x-t|+|y-t|+|v-t|) := by
  have h₁ := mill_score_growth (x-t)
  have h₂ := mill_score_growth (y-t)
  have h₃ := mill_score_growth (v-t)
  have hb := biasUnit_pos
  rw [millAt_pair]
  split
  · rw [millSplit,millSpare,millSpare]
    apply (abs_add_le _ _).trans
    linarith only [h₁,h₂,mul_nonneg hb.le (abs_nonneg (v-t))]
  rw [millNext,millSpare,gainMean,millPair_signal]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) h₃).trans
  rw [abs_mul,abs_mul 2,abs_of_pos biasUnit_pos,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show x+y-2*t = x-t+(y-t) by ring]
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le (x-t) (y-t)) hb.le,
    oddGaussianTail_bound (millPair t x y)]

theorem mill_growth_coarse {t : ℝ} (ht : |t| ≤ 0.022) (x y v : ℝ) :
    |millAt t (x,y,v)| ≤ 3.1+|x|+|y|+|v| := by
  apply (mill_growth t x y v).trans
  have hh := mul_le_of_le_one_left (show 0 ≤ |x-t|+|y-t|+|v-t| by positivity)
    biasUnit_bounds.2.2.2
  linarith only [hh,abs_sub x t,abs_sub y t,abs_sub v t,ht]

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem mill_input_sq (hp : MillLaw P) : (∫ x, x^2 ∂P) ≤ 1.1^2 := by
  have he := hp.integral standardG_memLp.integrable_sq (fun _ => sq_nonneg _)
  rw [standardG_second] at he
  exact he.trans (by norm_num)

theorem mill_envelope_sq (hp : MillLaw P) (hq : MillLaw Q) (x : ℝ) {f : ℝ × ℝ → ℝ}
    (mf : Measurable f) (hf : ∀ p, |f p| ≤ 3.1+|x|+|p.1|+|p.2|) :
    (∫ p, f p^2 ∂P.prod Q) ≤ (|x|+6)^2 := by
  have h₀ : RmsBound (P.prod Q) (fun _ => 3.1+|x|) (3.1+|x|) :=
    RmsBound.of_uniform probReal_univ.le measurable_const (by positivity)
      (ae_of_all _ fun _ => (abs_of_nonneg (by positivity)).le)
  have h₁ : RmsBound (P.prod Q) (fun p => |p.1|) 1.1 := by
    have hi : MemLp (fun p => p.1) 2 (P.prod Q) :=
      (hp.lp standardG_memLp).comp_measurePreserving measurePreserving_fst
    refine RmsBound.of_square (continuous_abs.measurable.comp measurable_fst)
      hi.abs.integrable_sq (by norm_num) ?_
    simp_rw [sq_abs]
    rw [integral_fun_fst (fun x => x^2),probReal_univ,one_smul]
    exact mill_input_sq hp
  have h₂ : RmsBound (P.prod Q) (fun p => |p.2|) 1.1 := by
    have hi : MemLp (fun p => p.2) 2 (P.prod Q) :=
      (hq.lp standardG_memLp).comp_measurePreserving measurePreserving_snd
    refine RmsBound.of_square (continuous_abs.measurable.comp measurable_snd)
      hi.abs.integrable_sq (by norm_num) ?_
    simp_rw [sq_abs]
    rw [integral_fun_snd (fun x => x^2),probReal_univ,one_smul]
    exact mill_input_sq hq
  have hu := (((h₀.add h₁).add h₂).shrink mf (ae_of_all _ hf)).bound
  rw [← rms_sq]
  exact pow_le_pow_left₀ (rms_nonneg _ _) (by linarith only [hu]) 2

end
end V8.RealModel
