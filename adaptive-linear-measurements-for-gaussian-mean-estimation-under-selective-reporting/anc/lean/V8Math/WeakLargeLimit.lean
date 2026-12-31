import V8Math.WeakLarge
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Asymptotics
open scoped Topology

variable {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ}

def BudgetDomain (N m : ℕ) (ε : ℝ) := 1 ≤ m ∧ m ≤ N ∧ ε ∈ Ioc (0:ℝ) (1/2)

theorem weakLeading_pos {k : ℕ} {e : ℝ} (he : e ∈ Ioc (0:ℝ) (1/2))
    (hk : 1 < (k:ℝ)*e^2) : 0 < weakLeading k e :=
  div_pos (pow_pos (radius_bounds he.1 he.2).1 _) (mul_pos (by norm_num) (log_pos hk))

theorem weak_large_equiv (ha : ∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i))
    (hb : Tendsto (fun i => m i*ε i^2) F atTop) :
    let W := fun i => weakLeading (m i) (ε i)
    let D := fun i => countRisk (m i) (ε i) (logScale (m i*ε i^2)-2)
    IsEquivalent F (fun i => adaptiveMinimax (N i) (m i) (ε i)) W ∧
    IsEquivalent F (fun i => fixedMinimax (N i) (m i) (ε i)) W ∧
    IsEquivalent F (fun i => thresholdMinimax (m i) (ε i)) W ∧ IsEquivalent F D W := by
  intro W D
  let x := fun i => logScale (m i*ε i^2)
  have hx : Tendsto x F atTop := logScale_tendsto.comp hb
  have hx2 : Tendsto (fun i => x i^2) F atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hx
  have hl : Tendsto (fun i => 1-2^81/x i^2) F (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hx2.const_div_atTop (2^81))
  have hu : Tendsto (fun i => 1+32/x i) F (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hx.const_div_atTop 32)
  have main (f : ι → ℝ) (h : ∀ᶠ i in F,
      (1-2^81/x i^2)*W i ≤ f i ∧ f i ≤ (1+32/x i)*W i) : IsEquivalent F f W := by
    apply isEquivalent_of_tendsto_one
    have hw : ∀ᶠ i in F, 0 < W i := by
      filter_upwards [ha,hb.eventually (eventually_gt_atTop 1)] with i hi ht
      exact weakLeading_pos hi.2.2 ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hw,h] with i hi ht
      exact (le_div_iff₀ hi).mpr ht.1
    · filter_upwards [hw,h] with i hi ht
      exact (div_le_iff₀ hi).mpr ht.2
  refine ⟨main _ ?_,main _ ?_,main _ ?_,main _ ?_⟩ <;>
    filter_upwards [ha,hb.eventually (eventually_ge_atTop 1),hx.eventually
      (eventually_ge_atTop 256)] with i hi ht hxi
  all_goals
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := weak_large_bounds hi.1 hi.2.1 hi.2.2 ht hxi
    have hf := batch_le_fixed (N i) (m i) hi.1 (ε i)
    rw [batch_all] at h₁ h₂ hf
    have hg := (batch_le_subset (N i) (m i) 1 (ε i)).trans
      (subset_threshold hi.2.2.1.le (Nat.zero_lt_succ 0) hi.2.1)
    rw [batch_fixed] at hg
  · exact ⟨h₁,h₂.trans (h₃.trans (h₄.trans h₅))⟩
  · exact ⟨h₁.trans hf,hg.trans (h₄.trans h₅)⟩
  · exact ⟨h₁.trans (h₂.trans h₃),h₄.trans h₅⟩
  · exact ⟨h₁.trans (h₂.trans (h₃.trans h₄)),h₅⟩

end
end V8.RealModel
