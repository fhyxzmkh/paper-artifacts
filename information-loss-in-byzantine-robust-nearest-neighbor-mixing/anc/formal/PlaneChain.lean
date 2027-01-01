import PlaneSplit
open Finset
noncomputable section
namespace NNM
variable {ι : Type} [DecidableEq ι]

lemma plane_chain (L : ι → ℝ) (bounds : ∀ i, 3/4 ≤ L i ∧ L i ≤ 1) (S : Finset ι) :
    ∀ a b : ℝ, 2 ≤ S.card → 3/4 ≤ a^2+b^2 → a^2+b^2 ≤ 1 →
      ∃ x y : ι → ℝ, (∀ i, x i^2+y i^2=L i) ∧
        (∑ i ∈ S, x i) = a ∧ (∑ i ∈ S, y i) = b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro a b count h u
    rw [card_insert_of_notMem hi] at count
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨r,s,rs,ab⟩ := plane_split a b (L i) (L j)
      (bounds i).1 (bounds i).2 (bounds j).1 (bounds j).2 h u
    have rest : ∃ x y : ι → ℝ, (∀ l, x l^2+y l^2=L l) ∧
        (∑ l ∈ S, x l) = a-r ∧ (∑ l ∈ S, y l) = b-s := by
      by_cases big : 2 ≤ S.card
      · exact ih _ _ big (by rw [ab]; exact (bounds j).1) (by rw [ab]; exact (bounds j).2)
      have single : S = {j} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
        (by rw [card_singleton]; omega) |>.symm
      refine ⟨fun l => if l=j then a-r else Real.sqrt (L l),fun l => if l=j then b-s else 0,
        ?_,by simp [single],by simp [single]⟩
      intro l
      by_cases e : l=j
      · simpa [e] using ab
      simp [e,Real.sq_sqrt (show 0 ≤ L l by linarith [(bounds l).1])]
    obtain ⟨x,y,q,v,w⟩ := rest
    refine ⟨fun l => if l=i then r else x l,fun l => if l=i then s else y l,?_,?_,?_⟩
    · intro l
      by_cases e : l=i
      · simpa [e] using rs
      simp [e,q]
    · rw [sum_insert hi,ite_eq_left rfl,sum_congr rfl (g := x)
        (fun l hl => ite_eq_right (show l ≠ i from fun e => hi (e ▸ hl))),v]
      ring
    · rw [sum_insert hi,ite_eq_left rfl,sum_congr rfl (g := y)
        (fun l hl => ite_eq_right (show l ≠ i from fun e => hi (e ▸ hl))),w]
      ring
end NNM
