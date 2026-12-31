import V8Math.SpreadLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Asymptotics
open scoped Topology

variable {ι : Type*} {F : Filter ι} {u S m y : ι → ℝ}

theorem spread_squeeze {c : ℝ} (hc : 0 < c)
    (hu : Tendsto u F atTop) (hs : ∀ᶠ i in F, 0 < S i) (hm : IsEquivalent F m S)
    (hy : ∀ᶠ i in F, 0 ≤ y i) (hl : ∀ᶠ i in F, spreadFactor (u i)*S i+c*y i ≤ m i) :
    IsLittleO F y m := by
  have he : Tendsto (fun i => m i/S i) F (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hs.mono fun _ h => h.ne')).mp hm
  have hp : ∀ᶠ i in F, 0 < m i := by
    filter_upwards [he.eventually (lt_mem_nhds zero_lt_one),hs] with i hi hS
    exact (div_pos_iff_of_pos_right hS).mp hi
  have hd : Tendsto (fun i => (1-spreadFactor (u i)/(m i/S i))/c) F (𝓝 0) := by
    simpa only [Function.comp_def,div_one,sub_self,zero_div] using!
      ((tendsto_const_nhds (x := (1:ℝ))).sub ((spread_limit.comp hu).div he one_ne_zero)).div_const c
  apply (isLittleO_iff_tendsto' (hp.mono fun _ h heq => (h.ne' heq).elim)).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
  · filter_upwards [hp,hy] with i h hh
    exact div_nonneg hh h.le
  filter_upwards [hp,hl] with i h hi
  rw [div_div_eq_mul_div,le_div_iff₀ hc,div_mul_eq_mul_div,le_sub_iff_add_le,
    ← add_div,div_le_iff₀ h]
  linarith only [hi]

theorem spread_outside_limit {N M : ι → ℕ} {ε : ι → ℝ}
    (seed : ι → QuerySeed) (d : ∀ i, LinearPlan (Fin (N i)) (Fin (M i)) (seed i).space)
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop)
    (hd : ∀ᶠ i in F, AllowedPlan noConstraint false (d i))
    (hr : ∀ᶠ i in F, sSup (planLosses (seed i) (d i) (ε i)) ≤ (radius (ε i)/u i)^2)
    (hm : IsEquivalent F (fun i => (M i : ℝ)) (fun i => starBudget (ε i) (u i)))
    (η : ℝ) (hη : 0 < η) :
    IsLittleO F (fun i => meanOutside (seed i) (d i) (u i) η) (fun i => (M i : ℝ)) := by
  have hk : 0 < spreadCharge (spreadConstant*η) := by
    unfold spreadCharge
    have := spreadConstant_pos
    positivity
  refine spread_squeeze hk hu ?_ hm (Eventually.of_forall fun _ => mean_outside_nonneg _ _ _ _) ?_
  · filter_upwards [he,hu.eventually (eventually_gt_atTop 0)] with i hi hj
    exact star_positive hi hj
  filter_upwards [he,hu.eventually (eventually_ge_atTop 129),hd,hr] with i hi hj hk hl
  exact spread_loss (seed i) (d i) hi hj hk hl hη

end
end V8.RealModel
