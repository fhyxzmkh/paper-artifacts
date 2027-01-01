import Unused
import RowValue
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

-- Concrete row Hilbert model. Work in left singular coordinates of D.
theorem wide_game (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1) (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (obs : ∀ i j, (combine (W i) X) j ∈ S)
    (F : Rows n E → ℝ) (t : ℝ) (nt : 0 ≤ t)
    (kx : IsCompact (convexHull ℝ (normalized (possible X W w) reward)))
    (data : ∀ d ∈ convexHull ℝ (possible X W w),
      (‖d‖ = 1 ∧ F d = reward d) ∨ Aligned n reward F d)
    (least : ∀ d ∈ convexHull ℝ (possible X W w), t*F d ≤ reward d)
    (D : Rows n E) (opt : reward D = t * F D)
    (proj : ∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0)
    (din : ∀ i, D i ∈ S) (orth : orthRows D)
    (q : Fin n → ℝ) (ge : ∀ i, ‖D i‖ ≤ q i) (mass : ∑ i, q i^2 = 1)
    (fill : F D = ∑ i, q i) :
    (∃ a ∈ actions n E, ∀ x ∈ possible X W w, t ≤ ⟪x,a⟫ / reward x) ∧
    ∃ Z : Rows n E, D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
      reward (D+Z) = F D ∧ reward (D-Z) = F D ∧
      ∀ b ∈ actions n E, min (⟪D+Z,b⟫/reward (D+Z)) (⟪D-Z,b⟫/reward (D-Z)) ≤ t := by
  obtain ⟨Z,hz,perp,m,op,om,np,nm⟩ := fill_rows S width D din orth q ge mass
  have plus : reward (D+Z) = F D := by rw [orth_reward _ op,fill]; exact sum_congr rfl (fun i _ => np i)
  have minus : reward (D-Z) = F D := by rw [orth_reward _ om,fill]; exact sum_congr rfl (fun i _ => nm i)
  have hid (i : ι) : ⟪Z,combine (W i) X⟫ = 0 := by
    rw [real_inner_comm]
    exact hidden_rows S _ _ (obs i) hz
  have pos (x : Rows n E) (h : x ∈ possible X W w) : 0 < reward x := by
    have u := ((gram_fiber X W w x).mp h).1.symm.trans one
    exact lt_of_lt_of_le zero_lt_one (reward_unit x u).1
  obtain ⟨u,v,a,b⟩ := gram_game X W w one n (actions n E) reward F t nt pos reward_hom
    kx ⟨0,act_zero⟩ act_convex act_compact (fun _ h => act_radius h) act_neg
    reward_cap reward_attain data least D Z opt proj hid perp m plus minus
  exact ⟨a,Z,u,v,plus,minus,b⟩
end NNM
