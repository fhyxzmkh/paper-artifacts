import V8Math.SignedCenteredInput
import V8Math.SignedPilotNumeric

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

def signedAbortPenalty {n k : ℕ} (z : SignedInputs n k) : ℝ := by
  classical
  exact if signedAbort z.2 then signedPilotResidual z.1^2 else 0

theorem signed_abort_penalty_meas (n k : ℕ) :
    Measurable (signedAbortPenalty (n := n) (k := k)) := by
  classical
  have hm : Measurable (fun z : SignedInputs n k => signedPilotResidual z.1) :=
    (signed_average_meas measurable_id).comp measurable_fst
  unfold signedAbortPenalty
  exact Measurable.ite (measurable_snd (signed_abort_meas k)) (hm.pow_const _) measurable_const

theorem signed_abort_penalty_integrable {n k : ℕ} {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) :
    Integrable (signedAbortPenalty (n := n) (k := k)) (signedInputLaw n k ε h) := by
  classical
  let _ := hh.prob he
  let P := copies (shapeLaw ε h) n
  let Q := copies (SignedGroupLaw ε h) k
  let E := {z : Fin k → Fin 4 → ℝ | signedAbort z}
  let f := fun z : Fin n → ℝ => signedPilotResidual z^2
  let g := E.indicator (fun _ => (1:ℝ))
  have hf : Integrable f P := (signed_average_lp (hh.lp he) n).integrable_sq
  have hg : Integrable g Q := (integrable_const (1:ℝ)).indicator (signed_abort_meas k)
  refine (hf.mul_prod hg).congr (ae_of_all _ fun z => ?_)
  change f z.1*g z.2 = signedAbortPenalty z
  unfold g signedAbortPenalty
  by_cases hz : signedAbort z.2
  · rw [indicator_of_mem (show z.2 ∈ E from hz),ite_eq_left hz,mul_one]
  · rw [indicator_of_notMem (show z.2 ∉ E from hz),ite_eq_right hz,mul_zero]

theorem signed_abort_penalty_bound {n k : ℕ} (hn : 0 < n) (hk : 2000 ≤ k)
    {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hns : 194 ≤ (n:ℝ)*ε^2) :
    (∫ z, signedAbortPenalty z ∂signedInputLaw n k ε h) ≤ capSquare ε*0.000001 := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2.trans (by norm_num)⟩
  classical
  let _ := hh.prob he'
  let P := copies (shapeLaw ε h) n
  let Q := copies (SignedGroupLaw ε h) k
  let E := {z : Fin k → Fin 4 → ℝ | signedAbort z}
  let f := fun z : Fin n → ℝ => signedPilotResidual z^2
  let g := E.indicator (fun _ => (1:ℝ))
  have hp := signed_abort_probability hk hh ⟨he.1.le,he.2⟩
  have hf : (∫ x, f x ∂P) ≤ capSquare ε+(1+ε)/(n:ℝ) :=
    shapeSum_sq hh he' hn
  have ha : (∫ x, g x ∂Q) = Q.real E := by
    unfold g
    rw [integral_indicator (signed_abort_meas k),setIntegral_const,smul_eq_mul,mul_one]
  have hEq (z : SignedInputs n k) : signedAbortPenalty z = f z.1*g z.2 := by
    unfold g signedAbortPenalty
    by_cases hz : signedAbort z.2
    · rw [indicator_of_mem (show z.2 ∈ E from hz),ite_eq_left hz,mul_one]
    · rw [indicator_of_notMem (show z.2 ∉ E from hz),ite_eq_right hz,mul_zero]
  simp_rw [hEq]
  rw [integral_prod_mul f g,ha,mul_comm]
  refine (mul_le_mul hp.le hf (integral_nonneg (fun z => sq_nonneg (signedPilotResidual z)))
    (Real.exp_pos _).le).trans ?_
  exact signed_abort_numeric he hns

end
end V8.RealModel
