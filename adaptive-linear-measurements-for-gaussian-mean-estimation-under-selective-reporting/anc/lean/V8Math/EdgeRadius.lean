import V8Math.RankWidth
import V8Math.TravelBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Artanh

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem radius_compare {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    ε/2 ≤ radius ε ∧ radius ε ≤ 2*ε := by
  have hp : 0 < 1-ε := by linarith [he.2]
  have hq : 0 < 1+ε := by linarith [he.1]
  have ht := log_le_sub_one_of_pos hp
  have hb := log_nonneg (show 1 ≤ 1+ε by linarith [he.1])
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  have hm : (1+ε)/(1-ε) ≤ 1+4*ε := (div_le_iff₀ hp).mpr (by nlinarith [he.1,he.2])
  unfold radius
  exact ⟨by rw [log_div hq.ne' hp.ne'];linarith,by linarith⟩

theorem radius_cosh {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    log (cosh (radius ε)) = -center ε := by
  have h : ε ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have ha : radius ε = artanh ε := by
    rw [artanh_eq_half_log (Ioo_subset_Icc_self h),radius,one_div_mul_eq_div]
  rw [ha,cosh_artanh h,one_div,log_inv,log_sqrt (by nlinarith [he.1,he.2]),center]

structure Edge where
  ε : ℝ
  B : ℝ
  sel : ε ∈ Ioc (0:ℝ) (1/2)
  big : 128 ≤ B

namespace Edge

variable (p : Edge)

def a := radius p.ε
def ξ := 2 * log (cosh p.a) / p.a^2
def h := (1 - 8/p.B^2)*p.a/p.B

theorem ep : 0 < p.ε := p.sel.1
theorem eu : p.ε ≤ 1/2 := p.sel.2
theorem bp : 0 < p.B := by linarith [p.big]
theorem ap : 0 < p.a := (radius_bounds p.ep p.eu).1
theorem au : p.a ≤ 0.55 := (radius_bounds p.ep p.eu).2
theorem ea : p.ε/2 ≤ p.a := (radius_compare p.sel).1
theorem ae : p.a ≤ 2*p.ε := (radius_compare p.sel).2

theorem xp : 0 < p.ξ :=
  div_pos (mul_pos (by norm_num) (log_pos (one_lt_cosh.mpr p.ap.ne'))) (pow_pos p.ap _)

theorem xu : p.ξ ≤ 1 := by
  have hl := log_le_log (cosh_pos p.a) (cosh_le_exp_half_sq p.a)
  rw [log_exp] at hl
  rw [ξ,div_le_iff₀ (pow_pos p.ap _)]
  linarith

theorem edge_identity :
    -p.a - p.ξ*p.a^2/2 = log (1-p.ε) ∧ p.a - p.ξ*p.a^2/2 = log (1+p.ε) := by
  have hu : 0 < 1+p.ε := by linarith [p.ep]
  have hl : 0 < 1-p.ε := by linarith [p.eu]
  rw [ξ,div_mul_cancel₀ _ (pow_pos p.ap 2).ne']
  unfold a
  rw [radius_cosh p.sel,center,radius,show 1-p.ε^2 = (1+p.ε)*(1-p.ε) by ring,
    log_mul hu.ne' hl.ne',log_div hu.ne' hl.ne']
  constructor <;> ring

end Edge

end
end V8.RealModel
