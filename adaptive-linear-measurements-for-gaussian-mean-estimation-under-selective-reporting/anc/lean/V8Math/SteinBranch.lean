import V8Math.SteinCoefficients

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {d : ℝ} {w : Option I → ℝ}

theorem mill_branch_energy (hd : 0 < d) (hw : rowRead w w = 1) (b : Bool) :
    (∫ x, ((millDuo I).branch b).rate d w x^2 ∂((millDuo I).branch b).law d) ≤ millF d := by
  have ht := (rampSign_abs b).le
  let _ := (mill_signed_band ht d).1
  have hi := (rampScore_bound ht hd).two (rampScore_meas _ _) (P := millSignal (rampSign b) d)
  have he := transformed_row (rampScore_meas _ _) hi (rampScore_mean ht hd)
    (fun i => w (some i)) 0
  simp only [sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  rw [preserved_integral (millDuo_join I b d) ((((millDuo I).branch b).rate_meas d w).pow_const 2)]
  simp_rw [millDuo_rate]
  rw [centerInput,integral_fun_fst (fun y =>
    rowRead (fun i => w (some i)) (rampScore (rampSign b) d ∘ y)^2),probReal_univ,one_smul,he]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (mill_row_mass hw)).trans
    (rampScore_fisher ht hd)

theorem mill_branch_kernel (hd : d ∈ Ioc (0:ℝ) 0.021) (hw : rowRead w w = 1)
    (hs : rowRead w (millAxis0 I 0.1) = 0) (b : Bool) :
    (∫ x, (millDuo I).kernelRow d (millAxis0 I 0.1) w (b,x)^2 ∂((millDuo I).branch b).law d) ≤
      ((1.025*0.012)^2 + 100*millUnit^4*w none^2)/(Fintype.card I+100) := by
  let t := rampSign b
  have ht : |t| ≤ 0.012 := (rampSign_abs b).le
  let _ := (mill_signed_band ht d).1
  let f := fun x => millKappa t d x-1
  have mf : Measurable f := (millKappa_cont ht d).measurable.sub_const _
  have bf : UniformBound f := (millKappa_uniform ht hd.1).sub (UniformBound.const 1)
  have hi := (millKappa_uniform ht hd.1).integrable (millKappa_cont ht d).measurable (μ := millSignal t d)
  have hz : (∫ x, f x ∂millSignal t d) = -((t*millBeta d)^2) := by
    unfold f
    rw [integral_sub hi (integrable_const _),millKappa_mean ht hd.1,integral_const,
      probReal_univ,one_smul];ring
  have hh : (∫ x, f x^2 ∂millSignal t d) ≤ (1.025*0.012)^2 := by
    have hh := integral_mono ((bf.two mf (P := millSignal t d)).integrable_sq)
      (integrable_const ((1.025*0.012)^2)) (fun x => sq_le_sq.mpr
        ((millKappa_bound ht hd.1 x).trans (le_abs_self _)))
    rwa [integral_const,probReal_univ,one_smul] at hh
  have he := probe_square mf (bf.two mf (P := millSignal t d)) hz (millWeights w)
  have mg : Measurable (fun x => (millDuo I).kernelRow d (millAxis0 I 0.1) w (b,x)^2) :=
    (((millDuo I).kernelRow_meas d _ _).comp (tag_meas b)).pow_const _
  rw [preserved_integral (millDuo_join I b d) mg]
  simp_rw [millDuo_kernel b d w _ hs]
  change (∫ x, rowRead (millWeights w) (f ∘ x.1)^2 ∂centerInput I (millSignal t d)) ≤ _
  rw [centerInput,integral_fun_fst (fun y => rowRead (millWeights w) (f ∘ y)^2),probReal_univ,one_smul]
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left hh
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl).trans (millWeights_row hd hw hs b))

end
end V8.RealModel
