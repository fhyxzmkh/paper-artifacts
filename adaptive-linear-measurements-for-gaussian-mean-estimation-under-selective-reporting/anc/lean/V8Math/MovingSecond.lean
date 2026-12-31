import V8Math.MovingReport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem lastActive_second {a b c s : ℝ} (hs : 0 ≤ s) (ha : |a| ≤ capBiasUnit)
    (hc : |c| ≤ capBiasUnit*s) (x : ℝ) (hb : |b-c| ≤ capBiasUnit*|x|) :
    |(a+b)^2-(a+c)^2| ≤ capBiasUnit^2*x^2 + (2*capBiasUnit^2*|x|) * (1+s) := by
  have hp := biasUnit_pos
  have hv : |a+c| ≤ capBiasUnit*(1+s) :=
    ((abs_add_le a c).trans (add_le_add ha hc)).trans (le_of_eq (by ring))
  have hw : |a+b| ≤ capBiasUnit*(1+s)+capBiasUnit*|x| := by
    have he := abs_add_le (a+c) (b-c)
    rw [show a+c+(b-c)=a+b by ring] at he
    exact he.trans (add_le_add hv hb)
  rw [sq_sub_sq,abs_mul,add_sub_add_left_eq_sub]
  apply (mul_le_mul ((abs_add_le _ _).trans (add_le_add hw hv)) hb (abs_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by linear_combination capBiasUnit^2 * sq_abs x)

theorem moveT_last_second (t x : ℝ) (p : OtherPairs) :
    |moveT true t x p^2-moveT true t 0 p^2| ≤
      capBiasUnit^2*x^2 + (2*capBiasUnit^2*|x|) * (1+(|p.1.1|+2*|t|)) := by
  simp only [moveT,placePair,ite_true,shiftedGroup,groupT,groupU]
  split
  · rename_i h
    have ha := (capFour_abs _).trans (mul_le_mul_of_nonneg_left h
      (mul_nonneg (by norm_num) biasUnit_pos.le))
    rw [show 2*capBiasUnit*(1/2) = capBiasUnit by ring] at ha
    exact lastActive_second (by positivity) ha (spare_zero_size t p.1.1) x
      (spare_report_lip t x p.1.1)
  · rw [sub_self,abs_zero]
    positivity

theorem groupT_abs (p : Group3) :
    |groupT p| ≤ capBiasUnit*√2*(|p.1|+|p.2.1|+|p.2.2|) := by
  have hp := biasUnit_pos
  have h1 : |capScore 4 (groupU p)| ≤ capBiasUnit*√2*(|p.1|+|p.2.1|) := by
    apply (capFour_abs _).trans
    rw [groupU,abs_div,abs_of_pos (by positivity : (0:ℝ)<√2)]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_add_le _ _)
      (Real.sqrt_nonneg _)) (by positivity : 0 ≤ 2*capBiasUnit)).trans
    exact le_of_eq (by rw [← mul_div_assoc,div_eq_iff (by positivity)]
                       linear_combination -capBiasUnit*(|p.1|+|p.2.1|) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  unfold groupT
  rw [mul_add]
  split
  · exact (abs_add_le _ _).trans (add_le_add h1 (capTwo_abs _))
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add (capTwo_abs _) (capTwo_abs _))

theorem shiftedGroup_lp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → Group3} (mp : Measurable p)
    (hp : MemLp (fun x => (p x).1) 2 μ) (hq : MemLp (fun x => (p x).2.1) 2 μ)
    (hr : MemLp (fun x => (p x).2.2) 2 μ) (t : ℝ) :
    MemLp (fun x => shiftedGroup t (p x)) 2 μ := by
  have h1 : MemLp (fun x => |(p x).1-√2*t|) 2 μ := (hp.sub (memLp_const _)).norm
  have h2 : MemLp (fun x => |(p x).2.1-√2*t|) 2 μ := (hq.sub (memLp_const _)).norm
  have h3 : MemLp (fun x => |(p x).2.2-√2*t|) 2 μ := (hr.sub (memLp_const _)).norm
  apply (((h1.add h2).add h3).const_mul (capBiasUnit*√2)).mono
    ((shiftedGroup_meas t).comp mp).aestronglyMeasurable
  exact ae_of_all _ fun x =>
    (groupT_abs ((p x).1-√2*t,(p x).2.1-√2*t,(p x).2.2-√2*t)).trans (le_abs_self _)

theorem moveT_lp {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (last : Bool) (t x : ℝ) : MemLp (moveT last t x) 2 (otherLaw P Q R) := by
  have hi : MemLp (fun p : OtherPairs => p.1.1) 2 (otherLaw P Q R) :=
    ((hp.lp standardG_memLp).comp_measurePreserving
      (measurePreserving_fst (ν := Q))).comp_measurePreserving measurePreserving_fst
  have hj : MemLp (fun p : OtherPairs => p.1.2) 2 (otherLaw P Q R) :=
    ((hq.lp standardG_memLp).comp_measurePreserving
      (measurePreserving_snd (μ := P))).comp_measurePreserving measurePreserving_fst
  have hk : MemLp (fun p : OtherPairs => p.2) 2 (otherLaw P Q R) :=
    (hr.lp standardG_memLp).comp_measurePreserving measurePreserving_snd
  have hu : MemLp (fun p : OtherPairs => rawPair (x,p.1.1)) 2 (otherLaw P Q R) := by
    simp only [rawPair,div_eq_mul_inv]
    exact ((memLp_const x).add hi).mul_const _
  have mp : Measurable (fun p : OtherPairs => placePair last (rawPair (x,p.1.1)) p.1.2 p.2) := by
    cases last <;> simp [placePair,rawPair] <;> fun_prop
  apply shiftedGroup_lp mp _ _ _ t <;> cases last <;> first | exact hj | exact hk | exact hu

end
end V8.RealModel
