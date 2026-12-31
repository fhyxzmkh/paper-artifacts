import V8Math.SamplingKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N : ℕ}

def normalScore (θ : ℝ) (x : Fin N → ℝ) := rowRead (fun _ => 1) x-N*θ

theorem normalScore_meas (N : ℕ) (θ : ℝ) : Measurable (normalScore (N := N) θ) := by
  unfold normalScore rowRead
  fun_prop

theorem normalScore_lp (N : ℕ) (θ : ℝ) :
    MemLp (normalScore θ) 2 (normalSample N θ) := by
  have h : MemLp (fun x => x) 2 (gaussianReal θ 1) := memLp_id_gaussianReal' _ (by norm_num)
  exact (rowRead_lp h (fun _ : Fin N => 1)).sub (memLp_const _)

theorem normalScore_mean (N : ℕ) (θ : ℝ) :
    (∫ x, normalScore θ x ∂normalSample N θ) = 0 := by
  have h : MemLp (fun x => x) 2 (gaussianReal θ 1) := memLp_id_gaussianReal' _ (by norm_num)
  have hi := (rowRead_lp h (fun _ : Fin N => 1)).integrable (by norm_num)
  unfold normalScore normalSample copies
  rw [integral_sub hi (integrable_const _),rowRead_expectation h,integral_id_gaussianReal,
    integral_const,probReal_univ,one_smul]
  simp

theorem normalScore_info (N : ℕ) (θ : ℝ) :
    (∫ x, normalScore θ x^2 ∂normalSample N θ) = N := by
  have h := normalSample_translate N 0 θ
  rw [zero_add] at h
  rw [preserved_integral h ((normalScore_meas N θ).pow_const 2)]
  have he (x : Fin N → ℝ) : normalScore θ (fun i => x i+θ) = rowRead (fun _ => 1) x := by
    simp [normalScore,rowRead,Finset.sum_add_distrib]
  simp_rw [he]
  change (∫ x, rowRead (fun _ : Fin N => 1) x^2 ∂copies standardG N) = _
  unfold copies
  rw [rowRead_second standardG_memLp integral_id_gaussianReal,standardG_second]
  simp

theorem normalSample_expect (θ : ℝ) (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂normalSample N θ) =
    (∫ x, f x*exp (θ*rowRead (fun _ => 1) x) ∂gaussianRows (Fin N))*exp (-(N*θ^2/2)) := by
  rw [normalSample_density,byDensity,integral_withDensity_eq_integral_toReal_smul
    (rowWeight_meas _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [rowWeight,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rowRead,one_mul,← Finset.mul_sum]
  rw [mul_comm (exp _),mul_assoc,← exp_add,sub_eq_add_neg]

end
end V8.RealModel
