import V8Math.MillSpareCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t x v : ℝ}

theorem mill_spare_first (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022) (x u : ℝ) :
    |(∫ p, spareSlice t x p ∂P.prod Q)-(∫ p, spareSlice t u p ∂P.prod Q)| ≤
      (0.23/0.038)*|x-u| := by
  have hh := (spareRead_moment hp hq ht).scale (by positivity : 0 ≤ 1/0.038*|x-u|)
  apply (hh.diff ((spareSlice_lp hp hq t x).integrable (by norm_num))
    ((spareSlice_lp hp hq t u).integrable (by norm_num)) (spare_first_motion t x u)).trans
  exact le_of_eq (by ring)

theorem mill_spare_second (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022)
    (hx : |x| ≤ 10) :
    |(∫ p, spareSlice t x p^2 ∂P.prod Q)-(∫ p, spareSlice t 0 p^2 ∂P.prod Q)| ≤
      (8/0.038)*|x| := by
  have h₁ := (mill_gain_abs hp hq ht).scale (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := (spareRead_moment hp hq ht).scale (by norm_num : (0:ℝ) ≤ 8.02)
  have h₃ := ((h₁.add h₂).relax (show 2*3+8.02*0.23 ≤ (8:ℝ) by norm_num)).scale
    (by positivity : 0 ≤ 1/0.038*|x|)
  apply (h₃.diff (spareSlice_lp hp hq t x).integrable_sq (spareSlice_lp hp hq t 0).integrable_sq
    (spare_second_motion ht hx)).trans
  exact le_of_eq (by ring)

theorem mill_spare_local (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022)
    (hv : |v-t| ≤ 0.038) :
    (∫ p, (spareRegion t).indicator (fun q => |millNext t q.1 q.2 v|) p ∂P.prod Q) ≤ 4 := by
  have hh := (mill_gain_abs hp hq ht).add (MeanCeiling.const _ 1)
  have hm : Measurable (fun p : ℝ × ℝ => millPair t p.1 p.2) := by unfold millPair;fun_prop
  have m₁ : Measurable (fun p : ℝ × ℝ => |millNext t p.1 p.2 v|) :=
    continuous_abs.measurable.comp ((gainMean_meas.comp hm).add_const _)
  apply le_trans _ (show (3:ℝ)+1 ≤ 4 by norm_num)
  apply (hh.dominate (m₁.indicator (spareRegion_meas t)) _).bound
  intro p
  by_cases he : p ∈ spareRegion t
  · rw [indicator_of_mem he,abs_abs,millNext]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (millSpare_inner hv))
  rw [indicator_of_notMem he,abs_zero];positivity

end
end V8.RealModel
