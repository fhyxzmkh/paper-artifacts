import NuclearMed
open Matrix Finset
noncomputable section
namespace NNM

variable {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι]

theorem nuclear_recover (X : ι → Sq I) (U : Finset ι) (S : ι → Finset ι)
    (maj : U.card < Uᶜ.card) (size : ∀ i, (S i).card=Uᶜ.card)
    (near : ∀ i, Closest (fun j k => nuclear (X j-X k)) i (S i))
    (sep : ∀ i j k, i ∉ U → j ∉ U → k ∈ U → nuclear (X i-X j) < nuclear (X i-X k)) :
    let Y := fun i => center (S i) X
    (∀ i ∈ Uᶜ, Y i = center Uᶜ X) ∧
      ∀ Z, (∀ j, ∑ i, nuclear (Y i-Z) ≤ ∑ i, nuclear (Y i-Y j)) → Z=center Uᶜ X := by
  intro Y
  have q (i : ι) (h : i ∈ Uᶜ) : Y i = center Uᶜ X := by
    have sub : Uᶜ ⊆ S i := fun j hj => force_set (near i) (size i).ge hj
      (fun k hk => sep i j k (mem_compl.mp h) (mem_compl.mp hj) (by simpa using hk))
    unfold Y
    rw [eq_of_subset_of_card_le sub (size i).le]
  exact ⟨q,fun Z opt => majority_medoid Uᶜ Y _ Z (by rwa [compl_compl]) q opt⟩

theorem iso_recover (P : ℕ) (p : 0 < P) (D U : Finset ι) (a b s : ℝ)
    (hb : 0 < b) (hs : s=1 ∨ s= -1) (maj : U.card < Uᶜ.card)
    (S : ι → Finset ι) (size : ∀ i, (S i).card=Uᶜ.card) :
    let X := doubleX P U (tips D U) a b s
    let Y := fun i => center (S i) X
    (∀ i, Closest (fun j k => nuclear (X j-X k)) i (S i)) →
      ∀ Z, (∀ j, ∑ i, nuclear (Y i-Z) ≤ ∑ i, nuclear (Y i-Y j)) → Z=center Uᶜ X := by
  intro X Y near
  exact (nuclear_recover X U S maj size near (fun i j k hi hj hk => by
    obtain ⟨l,r⟩ := iso_nuclear_sep P p D U a b s hb hs i j k hi hj hk
    exact l.trans_lt r)).2
end NNM
