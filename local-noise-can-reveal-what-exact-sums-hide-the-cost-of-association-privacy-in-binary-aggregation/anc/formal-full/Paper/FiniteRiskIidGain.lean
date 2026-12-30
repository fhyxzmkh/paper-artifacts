import Paper.ExactBudget
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper

private theorem tanh_as_exp_ratio (z : ℝ) :
    Real.tanh z = (Real.exp (z + z) - 1) / (Real.exp (z + z) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_add]
  have hp := Real.exp_pos z
  have h₁ : 0 < Real.exp z + (Real.exp z)⁻¹ := add_pos hp (inv_pos.mpr hp)
  have h₂ : 0 < Real.exp z * Real.exp z + 1 := by positivity
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  field_simp

private theorem equalGain_four_exp_ratio (T : ℕ) :
    equalGain 4 T = (Real.exp (4 / (T : ℝ)) - 1) / (Real.exp (4 / (T : ℝ)) + 1) := by
  rw [equalGain, tanh_as_exp_ratio]
  by_cases hT : T = 0
  · simp [hT]
  · have hv : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    congr 3 <;> field_simp <;> ring

private theorem exp_reciprocal_enclosure {m : ℕ} (hm : 0 < m) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (h₁ : a^m ≤ 363916618873 / 133877442384 - 1 / 10^20)
    (h₂ : 363916618873 / 133877442384 + 1 / 10^20 ≤ b^m) :
    a ≤ Real.exp (1 / (m : ℝ)) ∧ Real.exp (1 / (m : ℝ)) ≤ b := by
  have hzp : 0 < Real.exp (1 / (m : ℝ)) := Real.exp_pos _
  have hpow : (Real.exp (1 / (m : ℝ))) ^ m = Real.exp 1 := by
    have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← Real.exp_natCast_mul, mul_one_div_cancel h0]
  obtain ⟨heLo, heHi⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  have hl : a ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m := by rw [hpow]; linarith only [h₁, heHi]
  have hu : (Real.exp (1 / (m : ℝ))) ^ m ≤ b ^ m := by rw [hpow]; linarith only [h₂, heLo]
  exact ⟨(pow_le_pow_iff_left₀ ha hzp.le hm.ne').1 hl,
    (pow_le_pow_iff_left₀ hzp.le hb hm.ne').1 hu⟩

private theorem expRatio_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) := by
  have hb := ha.trans h
  rw [div_le_div_iff₀ (by positivity : 0 < a + 1) (by positivity : 0 < b + 1)]
  nlinarith only [h]

private theorem equalGain_four_enclosure {m T : ℕ} (hm : 0 < m)
    (hTm : (4 : ℝ) / T = 1 / m) {a b lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a^m ≤ 363916618873 / 133877442384 - 1 / 10^20)
    (h₂ : 363916618873 / 133877442384 + 1 / 10^20 ≤ b^m)
    (hlo : lo ≤ (a - 1) / (a + 1)) (hhi : (b - 1) / (b + 1) ≤ hi) :
    lo ≤ equalGain 4 T ∧ equalGain 4 T ≤ hi := by
  obtain ⟨he₀, he₁⟩ := exp_reciprocal_enclosure hm ha hb h₁ h₂
  rw [equalGain_four_exp_ratio, hTm]
  exact ⟨hlo.trans (expRatio_mono ha he₀), (expRatio_mono (Real.exp_pos _).le he₁).trans hhi⟩

theorem equalGain_four_sixteen_enclosure :
    (0.124353001771 : ℝ) ≤ equalGain 4 16 ∧ equalGain 4 16 ≤ 0.124353001773 := by
  exact equalGain_four_enclosure (m := 4) (by decide) (by norm_num)
    (a := 1.28402541668774) (b := 1.28402541668775)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem equalGain_four_sixtyFour_enclosure :
    (0.031239831445 : ℝ) ≤ equalGain 4 64 ∧ equalGain 4 64 ≤ 0.031239831447 := by
  exact equalGain_four_enclosure (m := 16) (by decide) (by norm_num)
    (a := 1.06449445891785) (b := 1.06449445891786)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem equalGain_four_twoFiftySix_enclosure :
    (0.007812341057 : ℝ) ≤ equalGain 4 256 ∧ equalGain 4 256 ≤ 0.007812341059 := by
  exact equalGain_four_enclosure (m := 64) (by decide) (by norm_num)
    (a := 1.01574770858668) (b := 1.01574770858669)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Paper

