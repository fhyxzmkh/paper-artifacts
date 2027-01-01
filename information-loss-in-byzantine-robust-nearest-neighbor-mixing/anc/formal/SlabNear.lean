import RateSlab
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem slab_distance (P : ℕ) (D U : Finset ι) (a b s : ℝ) (hs : s^2=1)
    (i j : ι) :
    Real.sqrt (energy (gang P U a b (level D U) s i - gang P U a b (level D U) s j)) =
      distBlock D U (Real.sqrt (P*b^2+1/4)) i j := by
  unfold gang
  rw [slab_sub,slab_energy,←mul_sub,mul_pow,hs,one_mul]
  by_cases u : i ∈ U <;> by_cases v : j ∈ U
  · simp [distBlock,sig,level,u,v]
  · by_cases d : j ∈ D <;> norm_num [distBlock,sig,level,u,v,d,sub_right_comm a b a]
  · by_cases d : i ∈ D <;> norm_num [distBlock,sig,level,u,v,d]
  · simp [distBlock,sig,u,v,Real.sqrt_sq_eq_abs]

theorem slab_included (P : ℕ) (D U : Finset ι) (S : ι → Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (rows : ∀ i, (S i).card + U.card = Fintype.card ι)
    (a b : ℝ) (gap : (P:ℝ)*b^2 < 3/4)
    (near : ∀ i, Closest (fun j k => Real.sqrt (energy (gang P U a b (level D U) 1 j -
      gang P U a b (level D U) 1 k))) i (S i)) : ∀ i, U ⊆ S i := by
  let cross := Real.sqrt (P*b^2+1/4)
  have hc : 0 < cross := by unfold cross; positivity
  have hc' : cross < 1 := by
    unfold cross
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have nearest : ∀ i, Closest (distBlock D U cross) i (S i) := by
    simpa only [slab_distance P D U a b 1 (by norm_num)] using near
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

  exact inc
end NNM
