import V8Math.MillStatistic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {h : ℝ → ℝ}

def millOutcome (k : ℕ) (z : ℝ) (x : GainReserve k 0) :=
  z+0.012*(∑ i, millAt (millUnit*z) (x.1 i))

def millLoss (k : ℕ) (z : ℝ) (x : GainReserve k 0) :=
  min (millOutcome k z x^2) (4/millUnit^2)

def millTrial (n k : ℕ) (x : GainInputs n k 0) :=
  millLoss k (pilotZ n 0.012 x.1) x.2

theorem millOutcome_meas (k : ℕ) : Measurable (Function.uncurry (millOutcome k)) := by
  have hm (i : Fin k) : Measurable (fun x : ℝ × GainReserve k 0 =>
      millAt (millUnit*x.1) (x.2.1 i)) := by
    have hh : Measurable (fun x : ℝ × GainReserve k 0 => (millUnit*x.1,x.2.1 i)) :=
      (measurable_fst.const_mul _).prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using! millAt_joint.comp hh
  have hf := (Finset.measurable_fun_sum Finset.univ (fun i _ => hm i)).const_mul (0.012:ℝ)
  unfold Function.uncurry millOutcome
  exact measurable_fst.add hf

theorem millLoss_meas (k : ℕ) : Measurable (Function.uncurry (millLoss k)) :=
  ((millOutcome_meas k).pow_const _).min measurable_const

theorem millTrial_meas (n k : ℕ) : Measurable (millTrial n k) :=
  by
    have hm : Measurable (fun x : GainInputs n k 0 => (pilotZ n 0.012 x.1,x.2)) :=
      ((pilotZ_meas n 0.012).comp measurable_fst).prodMk measurable_snd
    simpa only [Function.comp_def,Function.uncurry_apply_pair,millTrial] using! (millLoss_meas k).comp hm

theorem millLoss_range (k : ℕ) (z : ℝ) (x : GainReserve k 0) :
    millLoss k z x ∈ Icc (0:ℝ) (4/millUnit^2) :=
  ⟨le_min (sq_nonneg _) (by positivity),min_le_right _ _⟩

theorem millTrial_bound (n k : ℕ) : UniformBound (millTrial n k) := by
  refine ⟨4/millUnit^2,by positivity,fun x => ?_⟩
  have hh := millLoss_range k (pilotZ n 0.012 x.1) x.2
  exact (abs_of_nonneg hh.1).le.trans hh.2

theorem millOutcome_error (x : GainInputs n k 0) :
    millRule.error 0.012 x = millOutcome k (pilotZ n 0.012 x.1) x.2 := by
  have hu := millUnit_pos
  simp only [GainRule.error,Finset.univ_eq_empty,Finset.sum_empty,add_zero,millOutcome,
    mill_pilot_eq,mul_div_cancel₀ _ hu.ne',millAt]
  rfl

theorem millOutcome_lp (hh : BandShape h) (z : ℝ) :
    MemLp (millOutcome k z) 2 (gainReserveLaw k 0 0.012 h) := by
  let _ := hh.prob mill_band
  have h₁ := (copies_sum_lp (millAt_lp hh (millUnit*z)) k).comp_measurePreserving
    (measurePreserving_fst (ν := copies (shapeLaw 0.012 h) 0))
  exact (memLp_const z).add (h₁.const_mul _)

theorem millOutcome_cost (hh : BandShape h) (k : ℕ) (z : ℝ) :
    (∫ x, millOutcome k z x^2 ∂gainReserveLaw k 0 0.012 h) ≤
      (z+millBudget k*millA h z)^2+millBudget k*millB2 h z := by
  let _ := hh.prob mill_band
  have ht := copies_joint_square (millAt_meas _) (millAt_lp hh (millUnit*z)) measurable_const
    (memLp_const (μ := shapeLaw 0.012 h) (0:ℝ)) z 0.012 k 0
  simp only [Finset.sum_const_zero,Nat.cast_zero,zero_mul,add_zero] at ht
  unfold millOutcome millA millB2 millBudget
  rw [ht]
  have h₁ (x : ℝ) : (k:ℝ)*0.012^2*(x/0.012) = k*0.012*x := by field_simp
  rw [h₁]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))

end
end V8.RealModel
