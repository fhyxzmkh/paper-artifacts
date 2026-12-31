import V8Math.SteinPosterior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

namespace RampDuo

variable {I : Type} [Fintype I] (r : RampDuo I) {d : ℝ}

theorem relative_zero (d : ℝ) (v : I → ℝ) (x : Bool × (I → ℝ)) :
    r.relative d v 0 x = 1 := (r.branch x.1).relative_zero d v x.2

theorem relative_local (hd : 0 < d) (v : I → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ a : ℝ in 𝓝 0, ∀ x, |r.relative d v a x-1| ≤ M*|a| := by
  let K := max ((r.branch true).slopeBound d v) ((r.branch false).slopeBound d v)
  have hK : 0 ≤ K := le_max_of_le_left ((r.branch true).slopeBound_nonneg hd v)
  have hk (b : Bool) : (r.branch b).slopeBound d v ≤ K := by
    cases b
    · exact le_max_right _ _
    exact le_max_left _ _
  refine ⟨2*K,by positivity,?_⟩
  have ht : Tendsto (fun a : ℝ => K*|a|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => K*|a|) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with a ha
  intro x
  have hh := ((r.branch x.1).displacement_bound hd v a x.2).trans
    (mul_le_mul_of_nonneg_right (hk x.1) (abs_nonneg a))
  exact (Real.abs_exp_sub_one_le (hh.trans (le_of_lt ha))).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end RampDuo

end
end V8.RealModel
