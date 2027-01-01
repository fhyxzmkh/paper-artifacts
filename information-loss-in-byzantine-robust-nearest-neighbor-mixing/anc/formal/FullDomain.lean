import Concrete
import ProjectWater
import Average
import CapPair
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem full_domain (hn : 0 < n) (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (obs : ∀ i j, (combine (W i) X) j ∈ S)
    (kx : IsCompact (convexHull ℝ (normalized (possible X W w) reward))) :
    ∃ D : Rows n E, ‖D‖ ≤ 1 ∧ (∀ i, D i ∈ S) ∧
      (∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0) ∧ 0 < water hn D ∧
      (∀ Y : Rows n E, ‖Y‖ ≤ 1 → 
        (∀ i, ⟪combine w X-Y,combine (W i) X⟫ = 0) →
        reward D / water hn D ≤ reward Y / water hn Y) ∧
      (∃ a ∈ actions n E, ∀ x ∈ possible X W w, reward D / water hn D ≤ ⟪x,a⟫ / reward x) ∧
      ∃ Z : Rows n E, D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
        reward (D+Z) = water hn D ∧ reward (D-Z) = water hn D ∧
        ∀ b ∈ actions n E, (⟪D+Z,b⟫/reward (D+Z) + ⟪D-Z,b⟫/reward (D-Z))/2 ≤
          reward D / water hn D := by
  obtain ⟨D,m,din,proj,pw,least,act,pair⟩ := concrete_game hn X W w one S width obs kx
  refine ⟨D,m,din,proj,pw,?_,act,pair⟩
  intro Y my py
  obtain ⟨Q,mq,sq,dot,nq,fq⟩ := project_water hn S Y my
  have pq (i : ι) : ⟪combine w X-Q,combine (W i) X⟫ = 0 := by
    rw [inner_sub_left,dot _ (obs i),←inner_sub_left,py]
  have posY : 0 < water hn Y := by
    have a (i : Fin n) : 0 ≤ filled hn Y i :=
      (norm_nonneg _).trans (show lengths Y i ≤ filled hn Y i from le_max_left _ _)
    obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero ((water_mass hn Y my).trans_ne one_ne_zero)
    exact sum_pos' (fun j _ => a j) ⟨i,mem_univ i,lt_of_le_of_ne (a i) (by
      intro z
      apply e
      rw [←z]; norm_num)⟩
  have non : 0 ≤ reward Q := by simpa using reward_cap Q 0 act_zero
  exact (least Q mq sq pq).trans ((div_le_div_iff₀ (posY.trans_le fq) posY).mpr
    (mul_le_mul nq fq posY.le (non.trans nq)))
end NNM
