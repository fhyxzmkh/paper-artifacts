import V8Math.QuadNormal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck
set_option maxRecDepth 9000

def value (k x : ℕ) := ungrid (horner k (x^2) 401)
def center (x : ℕ) := (x:ℝ)/S

theorem center_range {x : ℕ} (hx : x ≤ 12*S) : center x ∈ Icc (0:ℝ) 12 := by
  have hs := grid_pos
  rw [center,mem_Icc,div_le_iff₀ hs]
  exact ⟨by positivity,by exact_mod_cast hx⟩

theorem bell_value {x : ℕ} (hx : x ≤ 12*S) : |bell (center x)-value 0 x| ≤ 1/10^63 := by
  have hl : |bell (center x)-series 0 (arg x) 401| ≤ 1/10^105 := bell_error
    ((abs_of_nonneg (center_range hx).1).trans_le (center_range hx).2)
  have hu : |value 0 x-series 0 (arg x) 401| < 1/10^64 := horner_error 0 hx
  rw [abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hu.le).trans (by norm_num))

theorem area_value {x : ℕ} (hx : x ≤ 12*S) :
    |area (center x)-center x*value 2 x| ≤ center x*(1/10^63) := by
  have hl : |area (center x)-center x*series 2 (arg x) 401| ≤ 1/10^105*center x :=
    area_error (center_range hx)
  have hu : |value 2 x-series 2 (arg x) 401| < 1/10^64 := horner_error 2 hx
  have hn := (center_range hx).1
  apply (abs_sub_le _ (center x*series 2 (arg x) 401) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg hn,abs_sub_comm (series 2 _ _)]
  linarith only [hl,mul_le_mul_of_nonneg_left hu.le hn,hn]

theorem bell_signed (w : ℝ) : phi w = capBiasUnit/2*bell |w| := by
  rw [bell_eq,bell,bell,sq_abs]

theorem area_identity {w x g : ℝ} (hx : |w| = x)
    (ha : |area x-x*g| ≤ x*(1/10^63)) :
    ∃ v : ℝ, |v-g| ≤ 1/10^63 ∧ Q w = 1/2-capBiasUnit/2*w*v := by
  have hb := biasUnit_pos
  have he (y : ℝ) : Q y = 1/2-capBiasUnit/2*area y := by
    unfold area
    field_simp;ring
  by_cases hz : x = 0
  · have hw := abs_eq_zero.mp (hx.trans hz)
    refine ⟨g,by norm_num,?_⟩
    rw [hw,he 0,area_zero];ring
  have hp : 0 < x := lt_of_le_of_ne (hx ▸ abs_nonneg w) (Ne.symm hz)
  refine ⟨area x/x,?_,?_⟩
  · rw [div_sub' hz,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    rwa [mul_comm _ x]
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw] at hx
    rw [he,hx]
    field_simp
  rw [abs_of_nonpos hw] at hx
  rw [show w = -x by linarith,standardG_tail_symmetry,he x]
  field_simp;ring

end QuadCheck

end
end V8.RealModel
