import V8Math.GainSignalRisk
import V8Math.CopiesJoint

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev GainReserve (k j : ℕ) := (Fin k → Group3) × (Fin j → ℝ)
abbrev GainInputs (n k j : ℕ) := (Fin n → ℝ) × GainReserve k j

abbrev gainReserveLaw (k j : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  (copies (gainLaw ε h) k).prod (copies (shapeLaw ε h) j)

abbrev gainInputLaw (n k j : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  (pilotLaw n ε h).prod (gainReserveLaw k j ε h)

variable {n k j : ℕ} {ε : ℝ} {h : ℝ → ℝ}

def gainBlockError (ε t : ℝ) (x : GainReserve k j) :=
  t/(capBiasUnit*ε)+ε*((∑ i, gainAt t (x.1 i))+(∑ i, singleAt t (x.2 i)))

def gainTotalError (ε : ℝ) (x : GainInputs n k j) :=
  gainBlockError ε (gainPilot n x.1) x.2

theorem gainTotalError_meas (ε : ℝ) : Measurable (gainTotalError (n := n) (k := k) (j := j) ε) := by
  have hm : Measurable (fun x : GainInputs n k j => gainPilot n x.1) :=
    (gainPilot_meas _).comp measurable_fst
  have hg (i : Fin k) : Measurable (fun x : GainInputs n k j =>
      gainAt (gainPilot n x.1) (x.2.1 i)) := by
    have hx : Measurable (fun x : GainInputs n k j => (gainPilot n x.1,(Prod.fst x.2) i)) :=
      hm.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using! gainAt_joint.comp hx
  have hs (i : Fin j) : Measurable (fun x : GainInputs n k j =>
      singleAt (gainPilot n x.1) (x.2.2 i)) := by
    have hx : Measurable (fun x : GainInputs n k j => (gainPilot n x.1,(Prod.snd x.2) i)) :=
      hm.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using! singleAt_joint.comp hx
  unfold gainTotalError gainBlockError
  fun_prop

theorem gainBlock_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    MemLp (gainBlockError ε t) 2 (gainReserveLaw k j ε h) := by
  let _ := hh.prob he
  have hi := (copies_sum_lp (gainAt_lp hh he t) k).comp_measurePreserving
    (measurePreserving_fst (ν := copies (shapeLaw ε h) j))
  have hj := (copies_sum_lp (singleAt_lp hh he t) j).comp_measurePreserving
    (measurePreserving_snd (μ := copies (gainLaw ε h) k))
  exact (memLp_const _).add ((hi.add hj).const_mul _)

theorem gainBlock_conditional (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (∫ x, gainBlockError ε t x^2 ∂gainReserveLaw k j ε h) ≤
      gainCenter k j ε h t^2+gainVariance k j ε h t := by
  let _ := hh.prob he
  unfold gainBlockError
  rw [copies_joint_square (gainAt_meas t) (gainAt_lp hh he t) (singleAt_meas t)
    (singleAt_lp hh he t)]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)))

end
end V8.RealModel
