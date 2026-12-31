import V8Math.SteinLocal
import V8Math.SteinGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b : (J → ℝ) → ℝ}

theorem posterior_l1 (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b) (u : J → ℝ) :
    Tendsto (fun a => ∫ x, |postGap b u a (steinRead B x)| ∂r.law d) (𝓝 0) (𝓝 0) := by
  obtain ⟨M,hM,hR⟩ := r.relative_local hd (rowMix B u)
  obtain ⟨C,hC,hb'⟩ := hb
  have ht : Tendsto (fun a : ℝ => (1+C)*(M*|a|)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => (1+C)*(M*|a|)) := by fun_prop
    simpa using hc.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall (fun a => integral_nonneg fun x => abs_nonneg _)) ?_
  filter_upwards [hR] with a ha
  let T := steinRead B
  let g := fun z => signStep (postGap b u a z)
  have hg : UniformBound g := ⟨1,zero_le_one,fun z => signStep_bound _⟩
  have mg : Measurable g := signStep_meas.comp (postGap_meas h.1 u a)
  have he := posterior_gap ho hd h ⟨C,hC,hb'⟩ u a mg hg
  have h₁ : (fun x => |postGap b u a (steinRead B x)|) =
      fun x => postGap b u a (T x)*g (T x) :=
    funext fun x => (sign_abs_identity _).symm
  rw [h₁,he]
  apply (le_abs_self _).trans
  apply (abs_integral_le_integral_abs).trans
  have hh := (fairSign_bound.sub ((shiftPost_bound ⟨C,hC,hb'⟩ u a).comp T)).mul (hg.comp T)
  have mh : Measurable (fun x => (fairSign x-shiftPost b u a (T x))*g (T x)) :=
    (fairSign_meas.sub ((shiftPost_meas h.1 u a).comp (steinRead_meas B))).mul (mg.comp (steinRead_meas B))
  have hi := ((hh.mul ((r.relative_bound hd (rowMix B u) a).sub (UniformBound.const 1))).integrable
    (mh.mul ((r.relative_meas _ _ _).sub_const 1)) (μ := r.law d)).abs
  refine le_trans (integral_mono hi (integrable_const ((1+C)*(M*|a|))) (fun x => ?_)) ?_
  · simp only [abs_mul]
    apply mul_le_mul _ (ha x) (abs_nonneg _) (by positivity)
    have hs : |fairSign x| = 1 := by unfold fairSign;split <;> norm_num
    apply (mul_le_of_le_one_right (abs_nonneg _) (signStep_bound _)).trans
    exact (abs_sub _ _).trans (add_le_add hs.le (hb' _))
  rw [integral_const,probReal_univ,one_smul]

end
end V8.RealModel
