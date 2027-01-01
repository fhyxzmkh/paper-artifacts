import Diagonal
import AlignRows
import Wide
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def leftBasis (X : Rows n E) : Coeff n := (diagonalize X).choose

def rotate (X : Rows n E) : Rows n E ≃ₗᵢ[ℝ] Rows n E :=
  rowIso (leftBasis X) (diagonalize X).choose_spec.1 (diagonalize X).choose_spec.2.1

lemma rotate_orth (X : Rows n E) : orthRows (rotate X X) :=
  (diagonalize X).choose_spec.2.2

lemma rotate_value (X Y : Rows n E) : reward (rotate X Y) = reward Y :=
  turn_reward (leftBasis X) (diagonalize X).choose_spec.1 (diagonalize X).choose_spec.2.1 Y

lemma rotate_in (X Y : Rows n E) (S : Submodule ℝ E) (h : ∀ i, Y i ∈ S) :
    ∀ i, (rotate X Y) i ∈ S := by
  intro i
  change (∑ j, leftBasis X i j • Y j) ∈ S
  exact S.sum_mem fun j _ => S.smul_mem _ (h j)

-- The row lengths after spectral diagonalization are the singular values.
def lengths (X : Rows n E) (i : Fin n) := ‖(rotate X X) i‖

theorem value_lengths (X : Rows n E) : reward X = ∑ i, lengths X i := by
  rw [←rotate_value X X,orth_reward _ (rotate_orth X)]
  rfl

def levelOf (hn : 0 < n) (X : Rows n E) : ℝ :=
  if h : ‖rotate X X‖ < 1 then (fill_level _ hn h).choose else 0
def filled (hn : 0 < n) (X : Rows n E) (i : Fin n) := max (lengths X i) (levelOf hn X)
def water (hn : 0 < n) (X : Rows n E) := ∑ i, filled hn X i

theorem water_boundary (hn : 0 < n) (X : Rows n E) (eq : ‖X‖ = 1) :
    ∀ i, filled hn X i = lengths X i := by
  intro i
  have h : ¬ ‖rotate X X‖ < 1 := by rw [(rotate X).norm_map,eq]; exact lt_irrefl _
  unfold filled levelOf
  rw [dite_eq_right h,max_eq_left (show 0 ≤ lengths X i from norm_nonneg _)]

theorem water_mass (hn : 0 < n) (X : Rows n E) (h : ‖X‖ ≤ 1) :
    ∑ i, filled hn X i ^ 2 = 1 := by
  rcases h.eq_or_lt with eq|lt
  · simp only [water_boundary hn X eq,lengths,←row_norm,(rotate X).norm_map,eq,one_pow]
  · have l : ‖rotate X X‖ < 1 := by rwa [(rotate X).norm_map]
    simp only [filled,levelOf,dite_eq_left l,lengths]
    exact (fill_level _ hn l).choose_spec.2

theorem water_data (hn : 0 < n) (X : Rows n E) (h : ‖X‖ ≤ 1) :
    (‖X‖ = 1 ∧ water hn X = reward X) ∨ Aligned n reward (water hn) X := by
  rcases h.eq_or_lt with eq|lt
  · exact Or.inl ⟨eq,by simp only [water,water_boundary hn X eq,value_lengths]⟩
  · have l : ‖rotate X X‖ < 1 := by rwa [(rotate X).norm_map]
    have p : 0 < levelOf hn X := by
      unfold levelOf
      rw [dite_eq_left l]
      exact (fill_level _ hn l).choose_spec.1
    exact Or.inr (frame_aligned X _ (rotate X) (rotate_value X) (rotate_orth X) _
      p (water_mass hn X h) rfl)

theorem water_pair (hn : 0 < n) (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (D : Rows n E) (h : ‖D‖ ≤ 1) (din : ∀ i, D i ∈ S) :
    ∃ Z : Rows n E, (∀ Y : Rows n E, (∀ i, Y i ∈ S) → ⟪Z,Y⟫ = 0) ∧
      ‖D‖^2+‖Z‖^2=1 ∧ reward (D+Z)=water hn D ∧ reward (D-Z)=water hn D := by
  let U := rotate D
  obtain ⟨R,hr,_,mass,op,om,np,nm⟩ :=
    fill_rows S width (U D) (rotate_in D D S din) (rotate_orth D)
      (filled hn D) (fun i => le_max_left _ _) (water_mass hn D h)
  refine ⟨U.symm R,?_,?_,?_,?_⟩
  · intro Y hy
    rw [←U.inner_map_map,U.apply_symm_apply,real_inner_comm]
    exact hidden_rows S _ _ (rotate_in D Y S hy) hr
  · rw [U.symm.norm_map]
    rwa [U.norm_map] at mass
  · rw [←rotate_value D,map_add]
    change reward (U D+U (U.symm R)) = _
    rw [U.apply_symm_apply,orth_reward _ op]
    exact sum_congr rfl fun i _ => np i
  · rw [←rotate_value D,map_sub]
    change reward (U D-U (U.symm R)) = _
    rw [U.apply_symm_apply,orth_reward _ om]
    exact sum_congr rfl fun i _ => nm i
end NNM
