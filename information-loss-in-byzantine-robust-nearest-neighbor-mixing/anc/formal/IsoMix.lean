import IsoTail
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem iso_mix (P : ℕ) (p : 0 < P) (D U : Finset ι) (S : ι → Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (rows : ∀ i, (S i).card + U.card = Fintype.card ι)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (ab : 2*a ≤ b) (small : b < 1/2)
    (balance : ∀ i, ((S i).card:ℝ)*a=U.card*b)
    (near : ∀ i, Closest (fun j l => Real.sqrt (energy (doubleX P U (tips D U) a b 1 j -
        doubleX P U (tips D U) a b 1 l))) i (S i)) :
    let X := doubleX P U (tips D U) a b
    (∀ i, center (S i) (X 1) = center (S i) (X (-1))) ∧
    (∀ i, Closest (fun j l => Real.sqrt (energy (X (-1) j-X (-1) l))) i (S i)) ∧
    (∀ i j, (X 1 i)ᵀ * X 1 j = (X (-1) i)ᵀ * X (-1) j) := by
  let cross := Real.sqrt (1/2+b^2+(b-2*a)^2)
  obtain ⟨c,d⟩ := iso_gap a b ha hb ab small
  have hc : 0 < cross := Real.sqrt_pos.mpr c
  have hc' : cross < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using d)
  have nearest : ∀ i, Closest (distBlock D U cross) i (S i) := by
    simpa only [iso_dist P p D U a b 1 (by norm_num)] using near
  have card : (D ∪ U).card = D.card + U.card :=
    card_union_of_disjoint (disjoint_left.mpr (fun {i} hi => dis i hi))
  have inc : ∀ i, U ⊆ S i := by
    apply include_U (D ∪ U)ᶜ D U _ S _ _ _ _ _ _ _ _ nearest
    · intro i
      simp only [mem_compl,mem_union]
      exact or_iff_not_imp_left.mpr (fun h => Classical.byContradiction h)
    · intro i hi
      exact ⟨fun hd => dis i hd hi,by simp [hi]⟩
    · intro i; rw [compl_compl,card]; have := rows i; omega
    · intro i; rw [card_compl]; have := rows i; omega
    · intro i; have := rows i; omega
    · intro i hi k hk j hj
      simp only [mem_compl,mem_union,not_or] at hi
      simp [distBlock,level,hi.1,hi.2,hk,hj,dis j hj,hc']
    · intro i hi k hk j hj
      simp only [mem_compl,mem_union,not_or] at hj
      simp [distBlock,level,hj.1,hj.2,hk,hi,dis i hi,hc']
    · intro i hi k hk j hj
      simp [distBlock,hi,hk,hj,hc]

  refine ⟨fun i => double_cancel _ _ _ _ _ _ (inc i) (balance i),?_,double_cross _ _ _ _ _⟩
  simpa only [iso_dist P p D U a b (-1) (by norm_num)] using nearest
end NNM
