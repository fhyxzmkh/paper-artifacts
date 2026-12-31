import V8Math.WeakRelative

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Asymptotics
open scoped Topology
variable {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ}

theorem weak_small_scales (ha : ∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i))
    (hn : Tendsto N F atTop) (hb : Tendsto (fun i => m i*ε i^2) F (𝓝 0)) :
    Tendsto ε F (𝓝 0) ∧ Tendsto (fun i => weakSmooth (m i) (ε i)) F (𝓝 0) ∧
      Tendsto (fun i => weakSlack (N i) (m i) (ε i)) F (𝓝 0) := by
  have hs : Tendsto (fun i => weakSmooth (m i) (ε i)) F (𝓝 0) := by
    simpa only [weakSmooth,Real.sqrt_zero] using hb.sqrt.sqrt
  have hu : Tendsto (fun i => √(m i*ε i^2)) F (𝓝 0) := by simpa using hb.sqrt
  have he : Tendsto ε F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (ha.mono (fun _ hi => hi.2.2.1.le)) ?_
    filter_upwards [ha] with i hi
    have hm : 1 ≤ (m i : ℝ) := by exact_mod_cast hi.1
    exact le_sqrt_of_sq_le (le_mul_of_one_le_left (sq_nonneg _) hm)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hh := (ht.const_div_atTop 1).sqrt
  refine ⟨he,hs,?_⟩
  simpa only [weakSlack,Function.comp_def,Real.sqrt_zero,zero_add] using hs.sqrt.add hh

theorem weak_small_equiv (ha : ∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i))
    (hn : Tendsto N F atTop) (hb : Tendsto (fun i => m i*ε i^2) F (𝓝 0)) :
    let W := fun i => weakSmall (N i) (ε i)
    IsEquivalent F (fun i => adaptiveMinimax (N i) (m i) (ε i)) W ∧
    IsEquivalent F (fun i => fixedMinimax (N i) (m i) (ε i)) W := by
  intro W
  obtain ⟨he,hs,hr⟩ := weak_small_scales ha hn hb
  let A := fun i => adaptiveMinimax (N i) (m i) (ε i)
  let B := fun i => fixedMinimax (N i) (m i) (ε i)
  let l := fun i => 1-(π^2+1+2^17)*weakSlack (N i) (m i) (ε i)
  have hl : Tendsto l F (𝓝 1) := by
    simpa only [mul_zero,sub_zero,l] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_mul (π^2+1+2^17))
  have hu : Tendsto (fun i => 1+ε i) F (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add he
  have h : ∀ᶠ i in F, l i ≤ A i/W i ∧ A i/W i ≤ B i/W i ∧ B i/W i ≤ 1+ε i := by
    filter_upwards [ha,hn.eventually (eventually_ge_atTop 16),
      hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hr.eventually (ge_mem_nhds zero_lt_one)] with i hi hiN hiS hiR
    have hp := weakSmall_pos (hi.1.trans hi.2.1) (ε i)
    have hm := batch_le_fixed (N i) (m i) hi.1 (ε i)
    rw [batch_all] at hm
    exact ⟨(le_div_iff₀ hp).mpr (weakSmall_lower hi hiN hiS hiR),
      div_le_div_of_nonneg_right hm hp.le,(div_le_iff₀ hp).mpr (weakSmall_upper hi)⟩
  exact ⟨isEquivalent_of_tendsto_one (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hl hu (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2.1.trans hi.2.2)),
    isEquivalent_of_tendsto_one (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hl hu (h.mono fun _ hi => hi.1.trans hi.2.1) (h.mono fun _ hi => hi.2.2))⟩

end
end V8.RealModel
