import RankCycles
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I S : Type} [Fintype I] [Fintype S] {k d : ℕ}

abbrev SetD (k d : ℕ) := Supports (Fin k) d

def completeList (σ : I → Perm k) (hdk : d ≤ k) :=
  ∀ t : SetD k d, ∀ a : ↥t.val ≃ Fin d, ∃ i : I,
    (∀ j, j ∈ t.val ↔ (σ i j).val < d) ∧
    ∀ j : ↥t.val, σ i j.val = Fin.castLE hdk (a j)

def bySet (σ : I → Perm k) (d : ℕ) (group : I → S) :=
  ∀ i j, (∀ v, (σ i v).val < d ↔ (σ j v).val < d) → group i = group j

structure CycleList (σ : I → Perm k) (hdk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (f : Fin k → ℝ) (t : SetD k d) where
  b : ↥t.val → I
  shown : ∀ v j, j ∈ t.val ↔ (σ (b v) j).val < d
  uniform : ∀ j : ↥t.val, ∃ e : ↥t.val ≃ Fin d, ∀ v, σ (b v) j.val = Fin.castLE hdk (e v)
  comparison : ∀ v (i j : ↥t.val),
    (localSign p u (σ (b v) i.val) (σ (b v) j.val):ℝ) = cutCmp f v.val i.val j.val

omit [Fintype I] in
theorem cycles [NeZero d] {σ : I → Perm k} {hdk : d ≤ k} {p : Fin k → ℝ} {u : ℝ}
    (hc : completeList σ hdk) (hs : strictList p d u)
    {f : Fin k → ℝ} (hf : Function.Injective f) (t : SetD k d) :
    Nonempty (CycleList σ hdk p u f t) := by
  let g (j : Fin d) := τ p u (Fin.castLE hdk j)
  have hg : Function.Injective g := by
    intro i j h
    simp only [g,τ,inv_inj,sub_left_inj] at h
    exact Fin.castLE_injective hdk (hs.2 _ _ i.isLt j.isLt h)
  obtain ⟨w,hw⟩ := ordered g hg (Fintype.card_fin d)
  have hn : Fintype.card ↥t.val = d :=
    (Fintype.card_coe _).trans (mem_powersetCard.mp t.property).2
  obtain ⟨a,ha⟩ := ordered (fun i : ↥t.val => f i.val)
    (hf.comp Subtype.val_injective) hn
  choose b hb he using fun v : ↥t.val => hc t ((a.trans (Equiv.subRight (a v))).trans w.symm)
  have he' (v j : ↥t.val) : σ (b v) j.val = Fin.castLE hdk (w.symm (a j - a v)) := he v j
  refine ⟨⟨b,hb,fun j => ⟨(a.trans (Equiv.subLeft (a j))).trans w.symm,fun v => he' v j⟩,?_⟩⟩
  intro v i j
  rw [local_cmp _ _ _ _ (hs.1 _ ((hb v _).mp i.property)) (hs.1 _ ((hb v _).mp j.property)),
    he',he']
  have hw' (i j : Fin d) : τ p u (Fin.castLE hdk (w.symm i)) <
      τ p u (Fin.castLE hdk (w.symm j)) ↔ i < j := by
    simpa only [g,Equiv.apply_symm_apply] using (hw (w.symm i) (w.symm j)).symm
  simp only [cmp,hw']
  exact shift_cmp _ a ha i j v

variable {σ : I → Perm k} {hdk : d ≤ k} {p : Fin k → ℝ} {u : ℝ}
    {f g : Fin k → ℝ} {t : SetD k d}

omit [Fintype I] [Fintype S] in
theorem same_cols (A : CycleList σ hdk p u f t) (B : CycleList σ hdk p u g t)
    {group : I → S} (hg : bySet σ d group) :
    ∑ v, col (countsBy σ d group) (A.b v) = ∑ v, col (countsBy σ d group) (B.b v) := by
  ext x
  simp only [Finset.sum_apply,col]
  cases x with
  | none => simp [countsBy]
  | some x =>
    obtain ⟨q,j,z⟩ := x
    by_cases hj : j ∈ t.val
    · obtain ⟨a,ha⟩ := A.uniform ⟨j,hj⟩
      obtain ⟨b,hb⟩ := B.uniform ⟨j,hj⟩
      let e := a.trans b.symm
      refine Eq.trans ?_ (Equiv.sum_comp e _)
      apply sum_congr rfl
      intro v _
      have hh := hg (A.b v) (B.b (e v)) (fun i => (A.shown v i).symm.trans (B.shown _ i))
      simp only [countsBy,hh,ha,hb,e,Equiv.trans_apply,Equiv.apply_symm_apply]
    · apply sum_congr rfl
      intro v _
      have hn (i : I) (h : j ∈ t.val ↔ (σ i j).val < d) :
          countsBy σ d group (some (q,j,z)) i = 0 := by
        simp only [countsBy]
        rw [ite_eq_right]
        exact fun ⟨_,he,hl⟩ => hj (h.mpr (he.symm ▸ hl))
      rw [hn _ (A.shown v _),hn _ (B.shown v _)]

omit [Fintype I] in
theorem ties (hp : tailConst p d u) (hs : strictList p d u)
    (i : I) (ha : ∀ j, j ∈ t.val ↔ (σ i j).val < d) (e : Pair k) :
    differences (laws σ p) e i = 0 ↔ left e ∉ t.val ∧ right e ∉ t.val := by
  change p (σ i (left e)) - p (σ i (right e)) = 0 ↔ _
  rw [sub_eq_zero,ha,ha]
  constructor
  · intro h
    have hl : ¬(σ i (left e)).val < d := by
      intro hl
      by_cases hr : (σ i (right e)).val < d
      · exact (simple_pairs k).distinct e ((σ i).injective (hs.2 _ _ hl hr h))
      · exact hs.1 _ hl (h.trans (hp _ (le_of_not_gt hr)))
    exact ⟨hl,fun hr => hs.1 _ hr (h.symm.trans (hp _ (le_of_not_gt hl)))⟩
  · rintro ⟨hl,hr⟩
    rw [hp _ (le_of_not_gt hl),hp _ (le_of_not_gt hr)]

theorem cycle_sign (hp : tailConst p d u) (A : CycleList σ hdk p u f t)
    (v : ↥t.val) (e : Pair k) :
    table (internalTable σ p u) (Pi.single (A.b v) 1) e =
      if left e ∈ t.val ∧ right e ∈ t.val then cutCmp f v.val (left e) (right e) else 0 := by
  rw [table_col]
  split
  · next h => exact A.comparison v ⟨_,h.1⟩ ⟨_,h.2⟩
  · next h =>
      simp only [col,internalTable]
      rw [local_missing, Rat.cast_zero]
      rw [A.shown v,A.shown v,not_and_or] at h
      exact h.imp (fun hl => hp _ (le_of_not_gt hl)) (fun hr => hp _ (le_of_not_gt hr))

#print axioms cycles
#print axioms same_cols
#print axioms cycle_sign
end Wd
end Certificate