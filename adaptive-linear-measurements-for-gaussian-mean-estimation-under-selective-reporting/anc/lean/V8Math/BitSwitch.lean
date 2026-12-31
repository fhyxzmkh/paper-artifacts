import V8Math.BitRootRatio

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

def alpha (l : ℝ) := if r l < 3.78 then K l 3.78/J 3.78 else 0
def cut (l : ℝ) := max (r l) 3.78
def jointKernel (l z : ℝ) := K l z-alpha l*J z

theorem cutoff_s : 3.78 < s := by linarith [s_range.1]

theorem K_upper {l : ℝ} (hl : 1 ≤ l) : K l 3.78 < 0.000008 := by
  have h : gaussianPDFReal (-0.59) 1 3.78/(2*l) ≤ gaussianPDFReal (-0.59) 1 3.78/2 :=
    div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (by norm_num) (by linarith)
  rw [K]
  apply lt_of_le_of_lt (sub_le_sub h (le_refl _))
  rw [unit_gaussian_pdf,unit_gaussian_pdf,show (3.78:ℝ)- -0.59 = 4.37 by norm_num,
    show (3.78:ℝ)- -1 = 4.78 by norm_num]
  linarith [site437.2.1,site478.1]

theorem J_lower : 0.00043 < J 3.78 := by
  rw [J,unit_gaussian_pdf,unit_gaussian_pdf,show (3.78:ℝ)-0.661 = 3.119 by norm_num,
    show (3.78:ℝ)-1 = 2.78 by norm_num]
  linarith [site3119.1,site278.2.1]

theorem alpha_range {l : ℝ} (hl : 1 ≤ l) : 0 ≤ alpha l ∧ alpha l < 0.03 := by
  unfold alpha
  split
  next h =>
    refine ⟨(div_pos ((K_pos (by linarith : 0 < l)).mpr h) (J_pos.mpr cutoff_s)).le,?_⟩
    rw [div_lt_iff₀ (J_pos.mpr cutoff_s)]
    linarith [K_upper hl,J_lower]
  norm_num

theorem alpha_zero {l : ℝ} (hl : 2.2 ≤ l) : alpha l = 0 := by
  unfold alpha
  exact ite_eq_right (fun h => (not_lt_of_ge hl) (root_small (by linarith) h))

theorem positive_region {l : ℝ} (hl : 1 ≤ l) (z : ℝ) :
    0 < jointKernel l z ↔ cut l < z := by
  have hp : 0 < l := by linarith
  by_cases hr : r l < 3.78
  · have hh : (3.78:ℝ) ∈ Ioo (r l) s := ⟨hr,cutoff_s⟩
    have ha : 0 < K l 3.78/J 3.78 := div_pos ((K_pos hp).mpr hr) (J_pos.mpr cutoff_s)
    rw [jointKernel,alpha,ite_eq_left hr,cut,max_eq_right hr.le,sub_pos]
    by_cases h : r l < z
    · by_cases hs : z < s
      · rw [← lt_div_iff₀ (J_pos.mpr hs)]
        exact (ratio_rising hl).lt_iff_lt hh ⟨h,hs⟩
      · have hn : J z ≤ 0 := le_of_not_gt (fun hh => hs (J_pos.mp hh))
        exact iff_of_true ((mul_nonpos_of_nonneg_of_nonpos ha.le hn).trans_lt
          ((K_pos hp).mpr h)) (cutoff_s.trans_le (le_of_not_gt hs))
    · have ht := (le_of_not_gt h).trans_lt hr
      have hu : K l z ≤ 0 := le_of_not_gt (fun hk => h ((K_pos hp).mp hk))
      exact iff_of_false (not_lt_of_ge (hu.trans (mul_pos ha
        (J_pos.mpr (ht.trans cutoff_s))).le)) (not_lt_of_ge ht.le)
  · rw [jointKernel,alpha,ite_eq_right hr,zero_mul,sub_zero,cut,max_eq_left (le_of_not_gt hr)]
    exact K_pos hp

end PrivateBit

end
end V8.RealModel
