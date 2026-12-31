import V8Math.GainReport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainPilot (n : ℕ) (y : Fin n → ℝ) := (∑ i, y i)/(n:ℝ)
def gainNoise (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :=
  gainPilot n y-gainOffset ε h

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem gainPilot_meas (n : ℕ) : Measurable (gainPilot n) := by unfold gainPilot;fun_prop

theorem gainNoise_meas (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) : Measurable (gainNoise n ε h) :=
  (gainPilot_meas n).sub_const _

theorem gainNoise_eq (hn : 0 < (n:ℝ)) (ε : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :
    gainNoise n ε h y = (1/(n:ℝ))*∑ i, centerReport ε h (y i) := by
  simp only [gainNoise,gainPilot,centerReport,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem gainNoise_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (hn : 0 < (n:ℝ)) :
    FourthLp (gainNoise n ε h) (pilotLaw n ε h) := by
  let _ := hh.prob he
  have hi : FourthLp (centerReport ε h) (shapeLaw ε h) := by
    simpa only [centerReport,sub_eq_add_neg] using!
      (shape_fourLp hh he).add (FourthLp.const (-gainOffset ε h))
  rw [funext (gainNoise_eq hn ε h)]
  exact (copies_fourLp hi n).scale _

theorem gainNoise_mean (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (hn : 0 < (n:ℝ)) :
    (∫ y, gainNoise n ε h y ∂pilotLaw n ε h) = 0 := by
  let _ := hh.prob he
  have hi : MemLp (centerReport ε h) 2 (shapeLaw ε h) := (hh.lp he).sub (memLp_const _)
  simp_rw [gainNoise_eq hn]
  rw [integral_const_mul,copies_mean (centerReport_meas _ _) hi,centerReport_mean hh he,
    mul_zero,mul_zero]

theorem gainNoise_second (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (hn : 0 < (n:ℝ)) :
    (∫ y, gainNoise n ε h y^2 ∂pilotLaw n ε h) ≤ (1+ε)/n := by
  let _ := hh.prob he
  have hi : MemLp (centerReport ε h) 2 (shapeLaw ε h) := (hh.lp he).sub (memLp_const _)
  simp_rw [gainNoise_eq hn,mul_pow]
  rw [integral_const_mul,copies_second (centerReport_meas _ _) hi,centerReport_mean hh he]
  field_simp
  linarith [centerReport_second hh he]

theorem gainNoise_fourth (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.02) (hn : 0 < (n:ℝ)) :
    (∫ y, gainNoise n ε h y^4 ∂pilotLaw n ε h) ≤ 4/n^2 := by
  have hu : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  let _ := hh.prob hu
  have hs := (centerReport_bound hh he).lp
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
  have h₂ : (∫ x, centerReport ε h x^2 ∂shapeLaw ε h)^2 ≤ 1.02^2 :=
    pow_le_pow_left₀ (integral_nonneg (fun _ => sq_nonneg _))
      ((centerReport_second hh hu).trans (by linarith [he.2])) 2
  have h₃ : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr h₁
  simp_rw [gainNoise_eq hn,mul_pow]
  rw [integral_const_mul,copies_fourth (centerReport_meas _ _) hs (centerReport_mean hh hu)]
  field_simp
  linarith only [centerReport_fourth hh he,
    mul_le_mul_of_nonneg_left h₂ h₃,h₃]

end
end V8.RealModel
