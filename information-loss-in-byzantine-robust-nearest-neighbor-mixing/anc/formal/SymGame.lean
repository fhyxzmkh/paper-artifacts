import Mirror
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem sym_game (S : Submodule ℝ E) (X : Set (Rows n E))
    (hx : X.Nonempty) (kx : IsCompact (convexHull ℝ X))
    (stable : ∀ x ∈ X, mirror S x ∈ X) :
    ∃ d ∈ convexHull ℝ X, mirror S d = d ∧ ∃ a ∈ actions n E,
      ∀ x ∈ X, reward d ≤ ⟪x,a⟫ := by
  obtain ⟨d,hd,a,ha,_,pay,_⟩ := game_value X (actions n E) reward hx kx
    ⟨0,act_zero⟩ act_convex act_compact reward_cap reward_attain
  have h : mirror S d ∈ convexHull ℝ X := by
    obtain ⟨κ,fi,p,x,hp,sp,hx,e⟩ := mem_convexHull_iff_exists_fintype.mp hd
    refine mem_convexHull_iff_exists_fintype.mpr
      ⟨κ,fi,p,fun i => mirror S (x i),hp,sp,fun i => stable _ (hx i),?_⟩
    simp only [←map_smul,←map_sum,e]
  let r : ℝ := 1/2
  have pr : 0 ≤ r := by unfold r; norm_num
  let y := r • d + r • mirror S d
  refine ⟨y,convex_convexHull ℝ X hd h pr pr (by unfold r; norm_num),?_,a,ha,?_⟩
  · simp only [y,map_add,map_smul,mirror_sq,add_comm]
  intro x hxx
  obtain ⟨b,hb,e⟩ := reward_attain y
  have u := reward_cap d b hb
  have v := reward_cap (mirror S d) b hb
  rw [mirror_reward] at v
  rw [←e]
  simp only [y,inner_add_left,real_inner_smul_left,r]
  linarith [pay x hxx]
end NNM
