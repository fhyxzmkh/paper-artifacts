import WaterSupport
import Mirror
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

lemma mirror_norm (S : Submodule ℝ E) (Y : Rows n E) : ‖mirror S Y‖ = ‖Y‖ := by
  have e := mirror_dot S Y Y
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg Y,norm_nonneg (mirror S Y)]

theorem project_water (hn : 0 < n) (S : Submodule ℝ E) (Y : Rows n E) (h : ‖Y‖ ≤ 1) :
    ∃ Q : Rows n E, ‖Q‖ ≤ 1 ∧ (∀ i, Q i ∈ S) ∧
      (∀ V : Rows n E, (∀ i, V i ∈ S) → ⟪Q,V⟫ = ⟪Y,V⟫) ∧
      reward Q ≤ reward Y ∧ water hn Y ≤ water hn Q := by
  let Q := (2:ℝ)⁻¹ • (Y + mirror S Y)
  have fix : mirror S Q = Q := by simp only [Q,map_smul,map_add,mirror_sq,add_comm]
  have dot (B : Rows n E) : 2 * ⟪B,Q⟫ = ⟪B,Y⟫ + ⟪mirror S B,Y⟫ := by
    have e := mirror_dot S B (mirror S Y)
    rw [mirror_sq] at e
    unfold Q
    rw [real_inner_smul_right,inner_add_right,e]
    ring
  have m : ‖Q‖ ≤ 1 := by
    unfold Q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [norm_add_le Y (mirror S Y),mirror_norm S Y]
  refine ⟨Q,m,fun i => (S.reflection_eq_self_iff _).mp
    (congrArg (fun X : Rows n E => X i) fix),?_,?_,?_⟩
  · intro V hv
    have f : mirror S V = V := by ext i; exact (S.reflection_eq_self_iff _).mpr (hv i)
    have e := dot V
    rw [f] at e
    rw [real_inner_comm V Q,real_inner_comm V Y]
    linarith
  · obtain ⟨a,ha,e⟩ := reward_attain Q
    have d := dot a
    rw [real_inner_comm Q a,e,real_inner_comm Y a,real_inner_comm Y (mirror S a)] at d
    linarith [reward_cap Y a ha,reward_cap Y _ (mirror_act S a ha)]
  rcases water_data hn Q m with ⟨u,_⟩|⟨s,τ,B,p,budget,nuc,fro,d,val⟩
  · have e := dot Q
    rw [fix,real_inner_self_eq_norm_sq,u] at e
    have eq : Q = Y := sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_sub_sq_real Q Y,norm_nonneg Y]))
    rw [eq]
  obtain ⟨count,eq⟩ := fill_tangent s τ p budget
  rw [Fintype.card_fin,←nuc,←fro] at count
  have a := water_support hn Y B h _ (inv_pos.mpr p).le count.le
  have b := water_support hn Y (mirror S B) h _ (inv_pos.mpr p).le
    (by rw [mirror_norm,mirror_reward]; exact count.le)
  linarith only [dot B,a,b,val,d,eq]
end NNM
