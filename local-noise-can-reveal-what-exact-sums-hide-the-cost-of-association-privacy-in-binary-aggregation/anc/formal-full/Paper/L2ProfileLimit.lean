import Paper.MomentSupportVector
import Paper.SupportApproximation

set_option autoImplicit false

namespace Paper

open Set MeasureTheory Topology Filter
open scoped NNReal RealInnerProductSpace

variable {α ι σ : Type*} [MeasurableSpace α] [Fintype ι]
variable {β : σ → Type*} [∀ i, MeasurableSpace (β i)]
variable {μ : Measure α} [IsProbabilityMeasure μ]
variable {ν : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (ν i)]

theorem l2_weight_norm_le {R : ℝ} (hR : 1 ≤ R) {w : Lp ℝ 2 μ}
    (hw : w ∈ l2WeightBox μ R) : ‖w‖ ≤ R := by
  have h := Lp.norm_le_of_ae_bound (f := w) (zero_le_one.trans hR) (by
    filter_upwards [hw] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hx.1)]
    exact hx.2)
  simpa [measureUnivNNReal] using h

theorem l2MomentBody_norm_bound (f : ι → Lp ℝ 2 μ) {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ B) {x : ι → ℝ} (hx : x ∈ l2MomentBody μ R f) : ‖x‖ ≤ R*B := by
  obtain ⟨w,hw,rfl⟩ := hx
  have hd := l2_weight_denominator_ge_one μ hw
  have hd₀ := zero_lt_one.trans_le hd
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ R*B by positivity)).2
  intro j
  change ‖⟪f j,w⟫/⟪constL2 μ 1,w⟫‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hd₀]
  apply (div_le_iff₀ hd₀).2
  exact (abs_real_inner_le_norm _ _).trans <|
    (mul_le_mul (hf j) (l2_weight_norm_le hR hw) (norm_nonneg _) hB).trans <|
      by rw [mul_comm B R]; exact le_mul_of_one_le_right (by positivity) hd

theorem compactSupport_layerBody_tendsto_of_profile {u : Filter σ} {R : ℝ} (hR : 1 ≤ R)
    (f : ι → Lp ℝ 2 μ) (g : ∀ i, ι → Lp ℝ 2 (ν i))
    (l : StrongDual ℝ (ι → ℝ))
    (hprof : Tendsto (fun i =>
      supportProfile (ν i) R (l2LinearObservable (g i) l) (compactSupport (l2MomentBody μ R f) l))
        u (𝓝 0)) :
    Tendsto (fun i => compactSupport (l2MomentBody (ν i) R (g i)) l) u
      (𝓝 (compactSupport (l2MomentBody μ R f) l)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hprof) ε hε] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  rw [Real.dist_eq]
  exact (abs_sub_le_abs_supportProfile_of_root (l2LinearObservable (g i) l) hR
    (supportProfile_compactSupport_l2MomentBody (g i) hR l)).trans_lt hi

theorem limit_mem_l2MomentBody_of_profile {u : Filter σ} [NeBot u] {R : ℝ} (hR : 1 ≤ R)
    (f : ι → Lp ℝ 2 μ) (g : ∀ i, ι → Lp ℝ 2 (ν i))
    (hprof : ∀ l : StrongDual ℝ (ι → ℝ), Tendsto (fun i =>
      supportProfile (ν i) R (l2LinearObservable (g i) l) (compactSupport (l2MomentBody μ R f) l))
        u (𝓝 0))
    {x : ι → ℝ} {x' : σ → ι → ℝ} (hx : Tendsto x' u (𝓝 x))
    (hm : ∀ᶠ i in u, x' i ∈ l2MomentBody (ν i) R (g i)) :
    x ∈ l2MomentBody μ R f :=
  limit_mem_of_compactSupport (compact_l2MomentBody μ R f) (l2MomentBody_nonempty μ hR f)
    (convex_l2MomentBody μ R f) (fun i => compact_l2MomentBody (ν i) R (g i))
    (fun i => l2MomentBody_nonempty (ν i) hR (g i)) hx hm
    (fun l => compactSupport_layerBody_tendsto_of_profile hR f g l (hprof l))

theorem eventually_mem_l2MomentBody_of_profile [ProperSpace (StrongDual ℝ (ι → ℝ))]
    {u : Filter σ} {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (f : ι → Lp ℝ 2 μ) (g : ∀ i, ι → Lp ℝ 2 (ν i))
    (hf : ∀ j, ‖f j‖ ≤ B) (hg : ∀ i j, ‖g i j‖ ≤ B)
    (hprof : ∀ l : StrongDual ℝ (ι → ℝ), Tendsto (fun i =>
      supportProfile (ν i) R (l2LinearObservable (g i) l) (compactSupport (l2MomentBody μ R f) l))
        u (𝓝 0))
    {x : ι → ℝ} (hx : x ∈ interior (l2MomentBody μ R f)) :
    ∀ᶠ i in u, x ∈ l2MomentBody (ν i) R (g i) := by
  have hK := compact_l2MomentBody μ R f
  have hne := l2MomentBody_nonempty μ hR f
  have hc (i : σ) := compact_l2MomentBody (ν i) R (g i)
  have hn (i : σ) := l2MomentBody_nonempty (ν i) hR (g i)
  refine eventually_mem_of_uniform_compactSupport hK hne hc hn
    (fun i => convex_l2MomentBody (ν i) R (g i)) hx ?_
  refine compactSupport_tendstoUniformlyOn_of_tendsto hK hne hc hn
    (B := ⟨R*B, by positivity⟩) (fun _ hy => l2MomentBody_norm_bound f hR hB hf hy)
    (fun i _ hy => l2MomentBody_norm_bound (g i) hR hB (hg i) hy)
    (fun l => compactSupport_layerBody_tendsto_of_profile hR f g l (hprof l)) ?_
  exact (isCompact_sphere (0 : StrongDual ℝ (ι → ℝ)) 1).totallyBounded

end Paper

