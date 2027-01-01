import Mirror
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

lemma fiber_pos (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (x : Rows n E) (h : x ∈ possible X W w) :
    0 < reward x :=
  lt_of_lt_of_le zero_lt_one (reward_unit x (((gram_fiber X W w x).mp h).1.symm.trans one)).1

theorem cap_pair (hn : 0 < n) (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (obs : ∀ i j, (combine (W i) X) j ∈ S)
    (a : Rows n E) (ha : a ∈ actions n E) (t : ℝ)
    (pay : ∀ x ∈ possible X W w, t ≤ ⟪x,a⟫ / reward x)
    (D : Rows n E) (m : ‖D‖ ≤ 1) (din : ∀ i, D i ∈ S)
    (proj : ∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0) :
    0 < water hn D ∧ t * water hn D ≤ reward D ∧
    ∃ Z : Rows n E, D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
      reward (D+Z) = water hn D ∧ reward (D-Z) = water hn D ∧
      ∀ b ∈ actions n E, (⟪D+Z,b⟫/reward (D+Z) + ⟪D-Z,b⟫/reward (D-Z))/2 ≤
        reward D / water hn D := by
  obtain ⟨Z,hz,mass,plus,minus⟩ := water_pair hn S width D m din
  obtain ⟨u,v⟩ := gram_pair X W w one D Z proj (fun i => hz _ (obs i))
    (by rw [real_inner_comm]; exact hz D din) mass
  have pos := fiber_pos X W w one
  have g := (le_div_iff₀ (pos _ u)).mp (pay _ u)
  have k := (le_div_iff₀ (pos _ v)).mp (pay _ v)
  have p := pos _ u
  rw [plus] at p
  refine ⟨p,?_,Z,u,v,plus,minus,?_⟩
  · rw [plus,inner_add_left] at g
    rw [minus,inner_sub_left] at k
    linarith [reward_cap D a ha]
  intro b hb
  rw [plus,minus,inner_add_left,inner_sub_left,←add_div,div_right_comm]
  apply (div_le_div_iff_of_pos_right p).mpr
  linarith [reward_cap D b hb]
end NNM
