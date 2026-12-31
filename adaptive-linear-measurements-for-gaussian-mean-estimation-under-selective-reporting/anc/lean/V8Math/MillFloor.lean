import V8Math.MillEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millK (p : ℕ) (d : ℝ) := ((p:ℝ)+1)*millY 0.012 d
def millB (d : ℝ) := 100*millUnit^2*millY 0.012 d
def millF (d : ℝ) := capBiasUnit*0.012^2/(d*(1-0.012))
def millC (N p : ℕ) (d : ℝ) :=
  √(p*millF d/N*(p*(1.025*0.012)^2+100*millUnit^4))
def millW (N : ℕ) (d : ℝ) := centerW N (millUnit*millJ d) 0.1
def millAlpha (N p : ℕ) (d : ℝ) := millW N d^2+2*millK p d
def millBracket (N p : ℕ) (d : ℝ) :=
  1-(1-millAlpha N p d)*(p-1:ℝ)*millY 0.012 d-millAlpha N p d*millK p d-
    2*millW N d*millC N p d
def millFloor (N p : ℕ) (d : ℝ) :=
  millJ d^2*millBracket N p d + (1-millUnit^2-millB d)/(millUnit^2*(N+100))-1/10^15

structure MillRange (N p : ℕ) (d : ℝ) : Prop where
  reports : 1000000 ≤ N
  rows : p ≤ 204
  width : d ∈ Icc (0.001:ℝ) 0.021

variable {N p k : ℕ} {d : ℝ}

theorem mill_range (hN : 1000000 ≤ N) (hp : p ≤ 204) (hk : k ≤ 100) :
    MillRange N p (millWidth k) := by
  refine ⟨hN,hp,?_,(mill_width_pos hk).2⟩
  unfold millWidth
  exact le_add_of_nonneg_right (by positivity)

namespace MillRange
variable (h : MillRange N p d)
include h

theorem D : d ∈ Ioc (0:ℝ) 0.021 := ⟨by linarith [h.width.1],h.width.2⟩
theorem size : (1000000:ℝ) ≤ N := by exact_mod_cast h.reports
theorem budget : (p:ℝ) ≤ 204 := by exact_mod_cast h.rows

theorem shift : 0 < millUnit*millJ d ∧ 0.012*millBeta d ∈ Icc (millUnit*millJ d) millUnit :=
  mill_shift_range h.D (by norm_num)

theorem K_range : millK p d ∈ Icc (0:ℝ) 0.011 := by
  have hy := mill_small_y h.D
  have hk := mul_le_mul (add_le_add_left h.budget 1) hy.2 hy.1 (by norm_num)
  unfold millK
  exact ⟨mul_nonneg (by positivity) hy.1,by linarith only [hk]⟩

theorem B_range : millB d ∈ Icc (0:ℝ) 0.000001 := by
  have hy := mill_small_y h.D
  have hb := mul_le_mul millUnit_sq.2 hy.2 hy.1 (by norm_num)
  unfold millB
  exact ⟨mul_nonneg (by positivity) hy.1,by linarith only [hb]⟩

theorem F_range : millF d ∈ Icc (0:ℝ) 0.12 := by
  have hd := h.D.1
  have hb := biasUnit_pos
  unfold millF
  constructor
  · exact div_nonneg (by positivity) (mul_nonneg hd.le (by norm_num))
  rw [div_le_iff₀ (mul_pos hd (by norm_num : (0:ℝ) < 1-0.012))]
  have hb' : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
  linarith only [hb',h.width.1]

omit h in
theorem W_sq : millW N d^2 = 1/(millUnit^2*millJ d^2*(N+100)) := by
  rw [millW,centerW,div_pow,one_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num

end MillRange

end
end V8.RealModel
