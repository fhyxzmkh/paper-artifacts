import V8Math.MeanCeiling

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t x : ℝ}

theorem mill_y_cost (hp : MillLaw P) :
    MeanCeiling P (fun y => |y|) 0.81 := by
  have hi := (hp.lp standardG_memLp).integrable (by norm_num)
  exact ⟨hi.abs,(ceiling_abs_mean hp).trans (by linarith only [biasUnit_upper])⟩

theorem mill_spare_cost (hp : MillLaw P) (ht : |t| ≤ 0.022) :
    MeanCeiling P (fun v => |millSpare t v|) 1 :=
  ⟨((millSpare_lp hp t).integrable (by norm_num)).abs,millSpare_abs hp ht⟩

theorem mill_jump_cost (hp : MillLaw P) (ht : |t| ≤ 0.022) :
    MeanCeiling P (fun v => 3.86^2+(3.86+|millSpare t v|)^2) (3.86^2+4.86^2) := by
  have hs := mill_spare_cost hp ht
  have h₂ : MeanCeiling P (fun v => |millSpare t v|^2) 1 := by
    simp_rw [sq_abs]
    exact ⟨(millSpare_lp hp t).integrable_sq,millSpare_second hp ht⟩
  have hh := (((MeanCeiling.const P (3.86^2+3.86^2)).add
    (hs.scale (by norm_num : (0:ℝ) ≤ 2*3.86))).add h₂).relax
    (by norm_num : 3.86^2+3.86^2+2*3.86*1+1 ≤ (3.86:ℝ)^2+4.86^2)
  convert hh using 1
  ext v
  ring

theorem millNext_meas (t x : ℝ) :
    Measurable (fun y : ℝ × ℝ => |millNext t x y.1 y.2|) := by
  have hm : Measurable (fun y : ℝ × ℝ => millPair t x y.1) := by unfold millPair;fun_prop
  have hh : Measurable (fun y : ℝ × ℝ => millNext t x y.1 y.2) :=
    (gainMean_meas.comp hm).add ((millSpare_meas t).comp measurable_snd)
  exact continuous_abs.measurable.comp hh

theorem mill_next_cost (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022) (hx : |x| ≤ 10) :
    MeanCeiling (P.prod Q) (fun p => |millNext t x p.1 p.2|) 13 := by
  have hi := ((MeanCeiling.const (P.prod Q) 10.044).add ((mill_y_cost hp).fst Q)).scale
    (by norm_num : (0:ℝ) ≤ 0.8)
  have hj := (hi.add (MeanCeiling.const _ 2)).add ((mill_spare_cost hq ht).snd P)
  apply (hj.relax (by norm_num : (0.8:ℝ)*(10.044+0.81)+2+1 ≤ 13)).dominate (millNext_meas t x)
  intro p
  rw [abs_abs,millNext,gainMean,millPair_signal]
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul 2,abs_of_pos biasUnit_pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := abs_sub (x+p.1) (2*t)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  exact add_le_add (mul_le_mul (biasUnit_upper.trans (by norm_num))
    (by linarith only [he,hx,ht,abs_add_le x p.1]) (abs_nonneg _) (by norm_num))
    (by linarith only [oddGaussianTail_bound (millPair t x p.1)])

end
end V8.RealModel
