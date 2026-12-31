import V8Math.EdgeLaw
import V8Math.EdgeChi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def logR (y : ℝ) := log (p.f y/p.g y)
def excess (y : ℝ) := p.logR y * p.f y-p.diff y

theorem logR_meas : Measurable p.logR := (p.fm.div p.gc.measurable).log

theorem chi_sandwich (y : ℝ) : 0 ≤ p.excess y ∧ p.excess y ≤ p.diff y^2/p.g y := by
  have hg := p.gp y
  have hf := p.fp y
  have h₁ := log_le_sub_one_of_pos (div_pos hg hf)
  rw [← inv_div,log_inv] at h₁
  have hl := mul_le_mul_of_nonneg_right h₁ hf.le
  rw [sub_mul,inv_div,div_mul_cancel₀ _ hf.ne',one_mul] at hl
  have h₂ := log_le_sub_one_of_pos (div_pos hf hg)
  have hu := mul_le_mul_of_nonneg_right h₂ hf.le
  have he : p.diff y = p.f y-p.g y := by rw [f];ring
  unfold excess logR
  rw [he]
  constructor
  · linarith
  · apply (sub_le_sub hu (le_refl (p.f y-p.g y))).trans
    apply le_of_eq
    field_simp

theorem excess_int : Integrable p.excess := by
  refine p.chi_int.mono' (p.logR_meas.mul p.fm |>.sub p.dm).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    change ‖p.excess y‖ ≤ _
    rw [Real.norm_of_nonneg (p.chi_sandwich y).1]
    exact (p.chi_sandwich y).2

theorem logR_prod : Integrable (fun y => p.logR y * p.f y) := by
  have h := p.excess_int.add p.di
  simpa only [excess,Pi.add_def,sub_add_cancel] using h

theorem logR_int : Integrable p.logR p.law := by
  rw [law,integrable_withDensity_iff p.fm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (p.fp x).le]
  exact p.logR_prod

theorem logR_bound : (∫ x, p.logR x ∂p.law) ≤ 5*p.J := by
  have h := (integral_mono p.excess_int p.chi_int (fun x => (p.chi_sandwich x).2)).trans
    p.chi_bound
  unfold excess at h
  rw [integral_sub p.logR_prod p.di,p.diff_zero,sub_zero] at h
  rw [law,integral_withDensity_eq_integral_toReal_smul p.fm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (p.fp x).le,smul_eq_mul,fun x => mul_comm (p.f x) _]
  exact h

end Edge

end
end V8.RealModel
