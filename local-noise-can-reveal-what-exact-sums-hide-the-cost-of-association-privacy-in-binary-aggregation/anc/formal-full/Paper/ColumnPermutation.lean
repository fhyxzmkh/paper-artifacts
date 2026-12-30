import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace Paper

/-- Equal counts of true bits allow a bijection preserving both Boolean values. -/
theorem exists_perm_of_count_true_eq {α : Type*} [Fintype α] (f g : α → Bool)
    (h : (Finset.univ.filter fun i => f i = true).card =
      (Finset.univ.filter fun i => g i = true).card) :
    ∃ e : Equiv.Perm α, ∀ i, g (e i) = f i := by
  have hCard (b : Bool) :
      (Finset.univ.filter fun i => f i = b).card =
        (Finset.univ.filter fun i => g i = b).card := by
    cases b
    · have hf := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun i => f i = true)
      have hg := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun i => g i = true)
      simp only [Bool.not_eq_true] at hf hg
      omega
    · exact h
  let fiber (b : Bool) : {i // f i = b} ≃ {i // g i = b} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hCard b)
  exact ⟨Equiv.ofFiberEquiv fiber, Equiv.ofFiberEquiv_map fiber⟩

end Paper
