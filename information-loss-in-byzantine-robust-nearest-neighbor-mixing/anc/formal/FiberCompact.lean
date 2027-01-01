import CapPair
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem reward_cont : Continuous (reward : Rows n E → ℝ) := by
  have bound (X Y : Rows n E) : reward X - reward Y ≤ Real.sqrt n * ‖X-Y‖ := by
    obtain ⟨a,ha,e⟩ := reward_attain X
    have b : ‖a‖ ≤ Real.sqrt n :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (act_radius ha)
    have u := (real_inner_le_norm (X-Y) a).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    rw [inner_sub_left,e,mul_comm] at u
    linarith [reward_cap Y a ha]
  apply LipschitzWith.continuous (K := ⟨Real.sqrt n,Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq,dist_eq_norm]
  apply abs_sub_le_iff.mpr
  exact ⟨bound X Y,by rw [norm_sub_rev]; exact bound Y X⟩

theorem normalized_compact (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) : IsCompact (normalized (possible X W w) reward) := by
  have eq : possible X W w = Metric.sphere (0 : Rows n E) 1 ∩
      {y | ∀ i, ⟪combine w X-y,combine (W i) X⟫ = 0} := by
    ext y
    -- The fiber is cut out by closed equalities on the sphere.
    rw [possible,Set.mem_ofPred_eq,gram_fiber,one]
    simp only [Set.mem_inter_iff,Metric.mem_sphere,dist_zero_right,Set.mem_ofPred_eq,eq_comm (a := (1:ℝ))]
  have k : IsCompact (possible X W w) := by
    rw [eq]
    apply (isCompact_sphere _ _).inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  exact k.image_of_continuousOn
    ((reward_cont.continuousOn.inv₀ (fun x hx => (fiber_pos X W w one x hx).ne')).smul
      continuousOn_id)
end NNM
