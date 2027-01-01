import SpinGrid
open Filter Topology Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Group4
theorem split_groups (U' : Finset ι) (budget : 3*U'.card ≤ Fintype.card ι) :
    ∃ g : ι → Group4, (∀ i, i ∈ U' ↔ g i=U) ∧
    (∀ i, (univ.filter fun j => g j=excludes (g i)).card = U'.card) ∧
    (U'ᶜ.filter fun j => g j ≠ A1).card ≤ 2*U'.card := by
  obtain ⟨B,hb,b⟩ := exists_subset_card_eq (show U'.card ≤ U'ᶜ.card by rw [card_compl]; omega)
  obtain ⟨C,hc,c⟩ := exists_subset_card_eq (show U'.card ≤ (U'ᶜ \ B).card by
    rw [card_sdiff_of_subset hb,card_compl]; omega)
  let g (i : ι) := if i ∈ U' then U else if i ∈ B then A0 else if i ∈ C then D else A1
  have q (i : ι) : i ∈ U' ↔ g i=U := by unfold g; split_ifs <;> simp [*]
  have eb : (univ.filter fun j => g j=A0) = B := by
    ext i
    by_cases e : i ∈ B
    · simp [g,e,mem_compl.mp (hb e)]
    · simp [g,e] <;> split_ifs <;> simp
  have ec : (univ.filter fun j => g j=D) = C := by
    ext i
    by_cases e : i ∈ C
    · obtain ⟨u,v⟩ := mem_sdiff.mp (hc e)
      simp [g,e,mem_compl.mp u,v]
    · simp [g,e] <;> split_ifs <;> simp
  refine ⟨g,q,?_,?_⟩
  · intro i
    unfold excludes
    split
    · rw [eb,b]
    · rw [ec,c]
  have sub : (U'ᶜ.filter fun j => g j ≠ A1) ⊆ B ∪ C := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    by_contra ne
    simp only [mem_union,not_or] at ne
    simp [g,ne.1,ne.2,mem_compl.mp u] at v
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
end NNM
