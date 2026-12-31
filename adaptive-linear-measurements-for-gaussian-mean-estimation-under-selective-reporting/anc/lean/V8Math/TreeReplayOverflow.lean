import V8Math.TreeReplayBudget
import V8Math.TreeReplayBlockLaw
import V8Math.TreeReplayCostBound
import V8Math.TreeOverflow

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem appendPilot_meas (pilot : Reports c.pilotCount) : Measurable (c.appendPilot pilot) := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.of_eval
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [appendPilot,Fin.addCases_left,Function.comp_def] using
      ((measurable_pi_apply j).comp measurable_snd : Measurable
        (fun w : c.seedPoint × Reports c.searchCount => w.2 j))
  · simpa only [appendPilot,Fin.addCases_right] using
      (measurable_const : Measurable (fun _ : c.seedPoint × Reports c.searchCount => pilot j))

theorem budget_ge_block_threshold :
    1+c.remainder+6*c.blocks ≤ c.budget := by
  have hb : 0 < c.blockSize := by unfold blockSize; positivity
  have hbR : 0 < (c.blockSize:ℝ) := by exact_mod_cast hb
  have hq : (c.blocks:ℝ) ≤ (c.searchCount:ℝ)/c.blockSize := by
    rw [le_div_iff₀ hbR]
    exact_mod_cast Nat.div_mul_le_self c.searchCount c.blockSize
  have hc : c.blocks ≤ ⌈(c.searchCount:ℝ)/c.blockSize⌉₊ :=
    by exact_mod_cast hq.trans (Nat.le_ceil _)
  have hm : c.remainder < c.blockSize := Nat.mod_lt c.searchCount hb
  change 1+c.remainder+6*c.blocks ≤ 1+c.blockSize+6*⌈(c.searchCount:ℝ)/c.blockSize⌉₊
  omega

theorem fixedPilot_abort_probability (p : Measure ℝ) [IsProbabilityMeasure p]
    (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor) (hB : 0 < c.blocks)
    (pilot : Reports c.pilotCount)
    (hmean : ∀ b : Fin c.blocks, (∫ w : c.seedPoint × Reports c.searchCount,
      (c.blockCost (c.appendPilot pilot w) b:ℝ) ∂(uniformSample c.labelCount).prod
        (Measure.pi fun _ : Fin c.searchCount => p)) ≤ 3) :
    let ν := (uniformSample c.labelCount).prod (Measure.pi fun _ : Fin c.searchCount => p)
    ν.real {w | (c.actualState (c.feedback+1) (c.appendPilot pilot w)).stopped = true} ≤
      (4*(c.blockSize:ℝ)^2)/(9*c.blocks) := by
  let ν := (uniformSample c.labelCount).prod (Measure.pi fun _ : Fin c.searchCount => p)
  let X := fun b (w : c.seedPoint × Reports c.searchCount) => (c.blockCost (c.appendPilot pilot w) b:ℝ)
  have hm (b : Fin c.blocks) : AEMeasurable (X b) ν := by
    exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      ((c.blockCost_meas b).comp (c.appendPilot_meas pilot))).aemeasurable
  have hi : iIndepFun X ν := (c.fixedPilot_blockCost_iIndep p pilot).comp
    (fun _ n => (n:ℝ)) (fun _ => measurable_of_countable _)
  have hb (b : Fin c.blocks) : ∀ᵐ w ∂ν, X b w ∈ Icc (0:ℝ) (2*c.blockSize) := by
    apply ae_of_all
    intro w
    refine ⟨Nat.cast_nonneg _,?_⟩
    change (c.blockCost (c.appendPilot pilot w) b:ℝ) ≤ 2*c.blockSize
    exact_mod_cast c.blockCost_le ht hD (c.appendPilot pilot w) b
  have ho := Search.block_budget_overflow hB hm hi hb hmean
  have hseed : ∀ᵐ w ∂ν, ∀ i, w.1 i < 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := uniformSample c.labelCount)
      (ν := Measure.pi fun _ : Fin c.searchCount => p)).ae c.almostEveryCoin_lt_one
  have hsub :
      {w | (c.actualState (c.feedback+1) (c.appendPilot pilot w)).stopped = true}
        ≤ᵐ[ν] {w | 6*(c.blocks:ℝ) < ∑ b, X b w} := by
    filter_upwards [hseed] with w hw
    intro hs
    have hover := (c.actual_abort_iff (c.appendPilot pilot w) hw).mp hs
    rw [c.idealSpent_total] at hover
    have hcap := c.budget_ge_block_threshold
    change (6*(c.blocks:ℝ)) < ∑ b, (c.blockCost (c.appendPilot pilot w) b:ℝ)
    rw [← Nat.cast_sum]
    exact_mod_cast (show 6*c.blocks < ∑ b, c.blockCost (c.appendPilot pilot w) b by omega)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ho

end TreeSearchParameters
end
end V8.RealModel

