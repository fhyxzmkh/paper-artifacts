import LatticeBounds

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Preprint.Lattice
open Paper

def bracket (e : ℝ) (a : ℕ) : Prop :=
  (a:ℝ)/10000000000 ≤ Real.exp (-e/2) ∧
  Real.exp (-e/2) ≤ ((a+1:ℕ):ℝ)/10000000000

private theorem q1 : bracket 1 6065306597 := by
  have he : Real.exp (-1/2)^2 = (Real.exp 1)⁻¹ := by
    rw [sq,← Real.exp_add,show (-1:ℝ)/2 + -1/2 = -1 by norm_num,Real.exp_neg]
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  have hp := Real.exp_pos 1
  unfold bracket
  push_cast
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp
    rw [he,← one_div,le_div_iff₀ hp]
    linarith
  · apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : 2 ≠ 0)).mp
    rw [he,← one_div,div_le_iff₀ hp]
    linarith

private theorem q2 : bracket 2 3678794411 := by
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  have hp := Real.exp_pos 1
  unfold bracket
  push_cast
  rw [show (-2:ℝ)/2 = -1 by norm_num, Real.exp_neg,← one_div,
    le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

private theorem q4 : bracket 4 1353352832 := by
  obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  have hp := Real.exp_pos 1
  have h : 2.71828182845904 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.71828182845905 := by
    constructor <;> linarith
  unfold bracket
  push_cast
  rw [show (-4:ℝ)/2 = -(1+1) by norm_num, Real.exp_neg,Real.exp_add,← one_div,
    le_div_iff₀ (mul_pos hp hp),div_le_iff₀ (mul_pos hp hp)]
  constructor <;> nlinarith [h.1,h.2]

def Upper (e : ℝ) (T n u : ℕ) : Prop :=
  ∀ (x : Paper.Matrix n T) (t : Fin T),
    (∑' z, iid (law (Real.exp (-e/2))) z * (estimate n (release x z) t - fractionPos x t)^2)
      ≤ u / (10:ℝ)^6

theorem fromCert {e : ℝ} {T n u a : ℕ} (he : 0 < e) (hn : 0 < n) (hb : bracket e a)
    (c : Cert T n a 10000000000 1024 u) : Upper e T n u := by
  intro x t
  have hq := Real.exp_pos (-e/2)
  have hl := Real.exp_lt_one_iff.mpr (show -e/2 < 0 by linarith)
  rw [(mse hn x t hq hl).tsum_eq]
  exact certified hn (by decide : 0 < (10000000000:ℕ)) hq hl (by simpa [bracket] using hb) c

theorem row1 : Upper 4 256 65536 21078 :=
  fromCert (by norm_num) (by decide) q4 (by decide +kernel)

theorem row2 : Upper 4 512 262144 20956 :=
  fromCert (by norm_num) (by decide) q4 (by decide +kernel)

theorem row3 : Upper 4 1024 1048576 20895 :=
  fromCert (by norm_num) (by decide) q4 (by decide +kernel)

theorem row4 : Upper 1 256 1048576 21079 :=
  fromCert (by norm_num) (by decide) q1 (by decide +kernel)

theorem row5 : Upper 2 256 1048576 5270 :=
  fromCert (by norm_num) (by decide) q2 (by decide +kernel)

theorem row6 : Upper 4 256 1048576 1318 :=
  fromCert (by norm_num) (by decide) q4 (by decide +kernel)

end Preprint.Lattice
