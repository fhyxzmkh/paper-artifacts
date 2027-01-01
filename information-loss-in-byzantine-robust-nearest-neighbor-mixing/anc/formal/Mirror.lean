import Water
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
def mirror (S : Submodule ℝ E) : Rows n E →ₗ[ℝ] Rows n E where
  toFun X := WithLp.toLp 2 (fun i => S.reflection (X i))
  map_add' X Y := by ext i; exact map_add S.reflection (X i) (Y i)
  map_smul' c X := by ext i; exact map_smul S.reflection c (X i)

variable (S : Submodule ℝ E)
lemma mirror_sq (X : Rows n E) : mirror S (mirror S X) = X := by
  ext i
  exact S.reflection_reflection (X i)

lemma mirror_dot (X Y : Rows n E) : ⟪mirror S X,mirror S Y⟫ = ⟪X,Y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact sum_congr rfl fun i _ => S.reflection.inner_map_map (X i) (Y i)

lemma mirror_act (X : Rows n E) (h : X ∈ actions n E) : mirror S X ∈ actions n E := by
  intro z
  change ‖∑ i, z i • S.reflection (X i)‖^2 ≤ _
  simpa only [map_sum,map_smul] using
    (show ‖S.reflection (∑ i, z i • X i)‖^2 ≤ _ by rw [S.reflection.norm_map]; exact h z)

lemma mirror_reward (X : Rows n E) : reward (mirror S X) = reward X := by
  obtain ⟨a,ha,e⟩ := reward_attain (mirror S X)
  obtain ⟨b,hb,f⟩ := reward_attain X
  apply le_antisymm
  · rw [←e,←mirror_dot S,mirror_sq]
    exact reward_cap _ _ (mirror_act S a ha)
  · rw [←f,←mirror_dot S]
    exact reward_cap _ _ (mirror_act S b hb)

lemma mirror_possible (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (obs : ∀ i j, (combine (W i) X) j ∈ S)
    (Y : Rows n E) (hy : Y ∈ possible X W w) : mirror S Y ∈ possible X W w := by
  obtain ⟨u,v⟩ := (gram_fiber X W w Y).mp hy
  apply (gram_fiber X W w _).mpr
  constructor
  · have e := mirror_dot S Y Y
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    rw [u]
    nlinarith [norm_nonneg Y,norm_nonneg (mirror S Y)]
  intro i
  have fix : mirror S (combine (W i) X) = combine (W i) X := by
    ext j
    exact (S.reflection_eq_self_iff _).mpr (obs i j)
  have e := mirror_dot S Y (combine (W i) X)
  rw [fix] at e
  rw [inner_sub_left,e,←inner_sub_left,v]
end NNM
