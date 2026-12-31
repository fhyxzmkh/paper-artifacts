import V8Math.FixedInversionLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge
open scoped Topology

theorem base_unit {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) : base ε ∈ Icc (1/2:ℝ) 1 := by
  rw [base]
  constructor
  · apply le_sqrt_of_sq_le
    nlinarith [he.1,he.2]
  exact Real.sqrt_le_one.mpr (by nlinarith)

theorem star_scaled {ε u : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 0 < u) :
    u^3/32*exp (u^2/2) ≤ starBudget ε u*ε^2 := by
  have hc := base_positive he
  have hr := (radius_bounds he.1 he.2).1
  have hx : 2*exp 1*base ε*(radius ε)^2 ≤ 2*3*1*(2*ε)^2 := by
    gcongr
    · linarith [exp_one_lt_d9]
    · exact (base_unit he).2
    · exact (radius_compare he).2
  have hh : 1 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [pi_gt_three])
  unfold starBudget
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_right hh (sq_nonneg ε),sq_nonneg ε]

theorem star_linear {ε u : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 8 ≤ u) :
    u ≤ starBudget ε u := by
  have ht : 0 < u := by linarith
  have hh : u ≤ u^3/32 := by
    have h : 32 ≤ u^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h ht.le]
  apply (hh.trans (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by positivity : 0 ≤ u^2/2)))).trans
  exact (star_scaled he ht).trans (mul_le_of_le_one_right (star_positive he ht).le
    (by nlinarith [he.1,he.2]))

variable {ι : Type*} {F : Filter ι} {ε u : ι → ℝ}

theorem star_growth (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop) :
    Tendsto (fun i => starBudget (ε i) (u i)) F atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [he,hu.eventually (eventually_ge_atTop 8),hu.eventually (eventually_ge_atTop x)]
    with i hi h8 hx
  exact hx.trans (star_linear hi h8)

end
end V8.RealModel
