import V8Math.ArithmeticSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

theorem machin_bracket {d : ℝ} (hd : 1 < d) (n : ℕ) :
    machinCut (2*n) d ≤ arctan d⁻¹ ∧ arctan d⁻¹ ≤ machinCut (2*n+1) d := by
  have hp : 0 < d := by linarith
  have hx : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  let f (i : ℕ) := d⁻¹^(2*i+1)/((2*i+1:ℕ):ℝ)
  have hm : Antitone f := by
    intro i j hij
    have he : 2*i+1 ≤ 2*j+1 := by omega
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) hx.le he)
      (by positivity) (by exact_mod_cast he)
  have hs := Real.hasSum_arctan (x := d⁻¹) (by rwa [Real.norm_eq_abs,abs_of_pos (by positivity)])
  have hh : HasSum (fun i => (-1)^i*f i) (arctan d⁻¹) := by
    simpa only [f,mul_div_assoc] using hs
  have he (m : ℕ) : machinCut m d = ∑ i ∈ Finset.range m, (-1)^i*f i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,inv_pow]
    field_simp
  rw [he,he]
  exact ⟨hm.alternating_series_le_tendsto hh.tendsto_sum_nat n,
    hm.tendsto_le_alternating_series hh.tendsto_sum_nat n⟩

theorem machin_bounds :
    16*machinCut 80 5-4*machinCut 81 239 ≤ π ∧
    π ≤ 16*machinCut 81 5-4*machinCut 80 239 := by
  have h := machin_bracket (by norm_num : (1:ℝ)<5) 40
  have g := machin_bracket (by norm_num : (1:ℝ)<239) 40
  norm_num only [show 2*40 = 80 by decide,show 80+1 = 81 by decide] at h g
  constructor <;> linarith only [h.1,h.2,g.1,g.2,Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

def atanRat (n : ℕ) (d : ℚ) := ∑ j ∈ Finset.range n, (-1:ℚ)^j / ((2*(j:ℚ)+1)*d^(2*j+1))

theorem atanRat_cast (n : ℕ) (d : ℚ) : (atanRat n d : ℝ) = machinCut n d := by
  unfold atanRat machinCut
  push_cast
  rfl

def piGrid : ℕ := 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148

set_option maxRecDepth 20000 in
theorem machin_check :
    (piGrid:ℚ)/10^105 < 16*atanRat 80 5-4*atanRat 81 239 ∧
    16*atanRat 81 5-4*atanRat 80 239 < (piGrid+1:ℚ)/10^105 := by decide +kernel

end QuadCheck

end
end V8.RealModel
