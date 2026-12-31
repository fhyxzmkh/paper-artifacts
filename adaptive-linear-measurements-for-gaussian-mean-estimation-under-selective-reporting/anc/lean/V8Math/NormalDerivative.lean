import V8Math.NormalTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N : ℕ} {d : (Fin N → ℝ) → ℝ}

theorem normalScore_pair (md : Measurable d) (bd : UniformBound d) (θ : ℝ) :
    (∫ x, d x*normalScore θ x ∂normalSample N θ) =
    (∫ x, d x*allSum N x ∂normalSample N θ) - normalExpect d θ*(N*θ) := by
  have h : MemLp (fun x => x) 2 (gaussianReal θ 1) := memLp_id_gaussianReal' _ (by norm_num)
  have hs : Integrable (allSum N) (normalSample N θ) :=
    (rowRead_lp h (fun _ : Fin N => 1)).integrable (by norm_num)
  have hi : Integrable (fun x => d x*allSum N x) (normalSample N θ) := by
    simp_rw [fun x => mul_comm (d x) _]
    exact bd.mul_integrable md hs
  change (∫ x, d x*(allSum N x-N*θ) ∂normalSample N θ) = _
  simp_rw [mul_sub]
  rw [integral_sub hi ((bd.integrable md).mul_const _),integral_mul_const]
  rfl

theorem normalExpect_deriv_nn (md : Measurable d) (hd : ∀ x, 0 ≤ d x)
    (bd : UniformBound d) (θ : ℝ) :
    HasDerivAt (normalExpect d) (∫ x, d x*normalScore θ x ∂normalSample N θ) θ := by
  rw [normalScore_pair md bd,normalSample_expect,normalExpect_formula md hd]
  have h := (normalTilt_derivative md hd bd θ).mul (normalTilt_scale N θ)
  unfold allSum at *
  convert h using 1
  ring

theorem normalExpect_offset (md : Measurable d) (bd : UniformBound d) (M : ℝ) :
    normalExpect d = fun θ => normalExpect (fun x => d x+M) θ-M := by
  funext θ
  rw [normalExpect,normalExpect,integral_add (bd.integrable md) (integrable_const _),
    integral_const,probReal_univ,one_smul,add_sub_cancel_right]

theorem normalExpect_analytic (md : Measurable d) (bd : UniformBound d) (θ : ℝ) :
    AnalyticAt ℝ (normalExpect d) θ := by
  obtain ⟨M,hm,h⟩ := bd
  have bb : UniformBound d := ⟨M,hm,h⟩
  have hn (x) : 0 ≤ d x+M := by linarith [(abs_le.mp (h x)).1]
  rw [normalExpect_offset md bb M]
  exact (normalExpect_analytic_nn (md.add_const _) hn (bb.add (UniformBound.const _)) θ).sub
    analyticAt_const

theorem normalExpect_deriv (md : Measurable d) (bd : UniformBound d) (θ : ℝ) :
    HasDerivAt (normalExpect d) (∫ x, d x*normalScore θ x ∂normalSample N θ) θ := by
  obtain ⟨M,hm,h⟩ := bd
  have bb : UniformBound d := ⟨M,hm,h⟩
  have hn (x) : 0 ≤ d x+M := by linarith [(abs_le.mp (h x)).1]
  have hh := (normalExpect_deriv_nn (md.add_const _) hn (bb.add (UniformBound.const _)) θ).sub_const M
  have hs := (normalScore_lp N θ).integrable (by norm_num)
  have hi : Integrable (fun x => d x*normalScore θ x) (normalSample N θ) :=
    hs.bdd_mul md.aestronglyMeasurable (c := M) (ae_of_all _ fun x => h x)
  simp_rw [add_mul,integral_add hi (hs.const_mul M),integral_const_mul M,normalScore_mean,mul_zero,
    add_zero] at hh
  rw [normalExpect_offset md bb M]
  exact hh

end
end V8.RealModel
