import V8Math.MillChord

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millPoly (z : ℝ) := -0.7394-1.457*(z-1)+0.025*(z-1)^2
def millMajor (q δ z : ℝ) := z^2+q*(millPoly z+0.74^2*q)+
  2*(0.8*δ)*(|z|+0.74*q)+(0.8*δ)^2+q*(800*0.012*capBiasUnit*δ+1/10^16)
def millP (q r : ℝ) := -(1+r)+q*(1.457+0.025*(1-r)+800*0.012*capBiasUnit)
  +0.8*(2*(0.121+0.900*r)+0.8*(1-r))

variable {q δ r z A B a b : ℝ}

theorem mill_poly_nonneg (hq : q ∈ Icc (0:ℝ) 0.0144) (z : ℝ) :
    0 ≤ z^2+q*(millPoly z+0.74^2*q) := by
  have hh := mul_le_mul_of_nonneg_left hq.2 hq.1
  unfold millPoly
  linarith only [sq_nonneg (z-1.507*q/2),mul_nonneg hq.1 (sq_nonneg z),hq.1,hh]

theorem mill_major_nonneg (hq : q ∈ Icc (0:ℝ) 0.0144) (hd : 0 ≤ δ) (z : ℝ) :
    0 ≤ millMajor q δ z := by
  have hx := hq.1
  have hb := biasUnit_pos
  unfold millMajor
  exact add_nonneg (add_nonneg (add_nonneg (mill_poly_nonneg hq z)
    (by positivity)) (sq_nonneg _)) (by positivity)

theorem millP_neg (hq : q ∈ Icc (0:ℝ) 0.0144) (hr : r ∈ Icc (0:ℝ) 1) :
    millP q r < -0.03 := by
  have hb : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  have hx := biasUnit_pos
  have h₁ := hr.1
  have h₂ := hr.2
  have hu := mul_le_mul hq.2 (show 1.457+0.025*(1-r)+800*0.012*capBiasUnit ≤
    1.457+0.025+800*0.012*0.798 by linarith only [hb,h₁]) (by linarith) (by norm_num)
  unfold millP
  linarith only [hu,h₁]

theorem mill_poly_estimate (hq : q ∈ Icc (0:ℝ) 0.0144) (hd : 0 ≤ δ)
    (hA : |A| ≤ 0.74) (hB : 2*z*A+B ≤ millPoly z)
    (ha : |a-A| ≤ 69*capBiasUnit*δ)
    (hb : |b-B| ≤ 800*0.012*capBiasUnit*δ+1/10^16) :
    (z+q*a)^2+q*b ≤ millMajor q δ z := by
  have h₀ := hq.1
  have hx : |q*(a-A)| ≤ 0.8*δ := by
    rw [abs_mul,abs_of_nonneg h₀]
    linarith only [mul_le_mul_of_nonneg_left ha h₀,
      mul_le_mul_of_nonneg_right (millBudget_small hq).1.le hd]
  have hy : |z+q*A| ≤ |z|+0.74*q := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg h₀]
    linarith only [mul_le_mul_of_nonneg_left hA h₀]
  have hz := mul_le_mul hx hy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hz
  have hh := (le_abs_self _).trans hz
  have hm := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hA.trans (le_abs_self _))) (sq_nonneg q)
  have he := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hf := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) h₀
  unfold millMajor
  linarith only [he,hh,hf,hm,mul_le_mul_of_nonneg_left hB h₀]

end
end V8.RealModel
