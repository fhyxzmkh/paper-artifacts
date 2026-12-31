import V8Math.GainSize

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem groupTest_mean {f : ℝ → ℝ} (hi : Integrable f standardG) :
    Integrable (groupTest f) groupG ∧
    (∫ p, groupTest f p ∂groupG) = 3*∫ x, f x ∂standardG := by
  have h₂ : MeasurePreserving (fun p : Group3 => p.2.1) groupG standardG :=
    (measurePreserving_fst (ν := standardG)).comp measurePreserving_snd
  have h1 : Integrable (fun p : Group3 => f p.1) groupG :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have h2 : Integrable (fun p : Group3 => f p.2.1) groupG :=
    h₂.integrable_comp_of_integrable hi
  have h3 : Integrable (fun p : Group3 => f p.2.2) groupG :=
    groupRight_preserving.integrable_comp_of_integrable hi
  have h4 : Integrable (fun p : Group3 => f p.1+f p.2.1) groupG := h1.add h2
  refine ⟨h4.add h3,?_⟩
  unfold groupTest
  rw [integral_add h4 h3,integral_add h1 h2,integral_fun_fst f,
    integral_fun_snd (fun p : ℝ × ℝ => f p.1),integral_fun_snd (fun p : ℝ × ℝ => f p.2),
    integral_fun_fst f,integral_fun_snd f,probReal_univ,probReal_univ]
  ring

theorem gain_shift_square (t : ℝ) : (∫ x, (x+t)^2 ∂standardG) = 1+t^2 := by
  simp_rw [show ∀ x : ℝ, x+t=x-(-t) from fun _ => by ring]
  rw [mean_sq_center standardG_memLp,standardG_second,integral_id_gaussianReal]
  ring

theorem gain_shift_lp (t : ℝ) : MemLp (fun p => gainT (translateTriple t p)) 2 groupG := by
  have hi : MemLp (fun x => x+t) 2 standardG := standardG_memLp.add (memLp_const t)
  exact gainT_lp_of (translateTriple_meas t)
    (hi.comp_measurePreserving measurePreserving_fst)
    (hi.comp_measurePreserving ((measurePreserving_fst (ν := standardG)).comp measurePreserving_snd))
    (hi.comp_measurePreserving groupRight_preserving)

theorem gain_single_lp (t : ℝ) : MemLp (fun x => rawSignScore (x+t)) 2 standardG :=
  raw_lp_of (measurable_id'.add_const t) (standardG_memLp.add (memLp_const _))

theorem gain_large_group (t : ℝ) :
    (∫ p, gainT (translateTriple t p)^2 ∂groupG) ≤ 36+4*(3*(1+t^2)) := by
  have hi : MemLp (fun x => x+t) 2 standardG := standardG_memLp.add (memLp_const t)
  obtain ⟨hj,hk⟩ := groupTest_mean hi.integrable_sq
  have h : Integrable (fun p => 36+4*groupTest (fun x => (x+t)^2) p) groupG :=
    (integrable_const _).add (hj.const_mul _)
  apply (integral_mono (gain_shift_lp t).integrable_sq h (fun p => gainT_square_size _)).trans
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,hk,gain_shift_square]

theorem gain_large_single (t : ℝ) :
    (∫ x, rawSignScore (x+t)^2 ∂standardG) ≤ 2+2*(1+t^2) := by
  have hi : MemLp (fun x => x+t) 2 standardG := standardG_memLp.add (memLp_const t)
  have h : Integrable (fun x => 2+2*(x+t)^2) standardG :=
    (integrable_const _).add (hi.integrable_sq.const_mul _)
  apply (integral_mono (gain_single_lp t).integrable_sq h (fun x => raw_square_size _)).trans
  rw [integral_add (integrable_const _) (hi.integrable_sq.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,gain_shift_square]

end
end V8.RealModel
