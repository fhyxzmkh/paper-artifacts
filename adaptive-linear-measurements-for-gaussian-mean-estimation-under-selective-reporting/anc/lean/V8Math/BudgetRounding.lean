import V8Math.StarGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {ι : Type*} {F : Filter ι} {S : ι → ℝ} {n : ι → ℕ} {b : ℝ}

theorem budget_rounded (hs : Tendsto S F atTop)
    (hn : ∀ᶠ i in F, |(n i:ℝ)-b*S i| ≤ 1) :
    Tendsto (fun i => n i/S i) F (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs.const_div_atTop 1)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hn,hs.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [Real.norm_eq_abs,div_sub' hp.ne',mul_comm (S i) b,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hi hp.le

theorem budget_floor_limit (hs : Tendsto S F atTop) (hb : 0 < b) :
    Tendsto (fun i => (⌊b*S i⌋₊:ℝ)/S i) F (𝓝 b) := by
  apply budget_rounded hs
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (mul_pos hb hi).le,Nat.lt_floor_add_one (b*S i)]

theorem budget_ceil_limit (hs : Tendsto S F atTop) (hb : 0 < b) :
    Tendsto (fun i => (⌈b*S i⌉₊:ℝ)/S i) F (𝓝 b) := by
  apply budget_rounded hs
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
  rw [abs_le]
  constructor <;> linarith [Nat.le_ceil (b*S i),Nat.ceil_lt_add_one (mul_pos hb hi).le]

theorem budget_positive (hs : Tendsto S F atTop) (hb : 0 < b)
    (hn : Tendsto (fun i => n i/S i) F (𝓝 b)) : ∀ᶠ i in F, 0 < n i := by
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hn.eventually (lt_mem_nhds hb)]
    with i hi hp
  have h : 0 < (n i:ℝ) := (div_pos_iff_of_pos_right hi).mp hp
  exact_mod_cast h

end
end V8.RealModel
