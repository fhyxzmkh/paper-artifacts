import RankParity
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {I S : Type} [Fintype I] [Fintype S] {d : ℕ} {t : SetD k d}
  {σ : I → Perm k} {group : I → S} {hk : d ≤ k}
  {p : Fin k → ℝ} {u : ℝ}

structure Orbit (σ : I → Perm k) (hk : d ≤ k) (t : SetD k d) where
  a : ↥t.val ≃ Fin d
  b : Equiv.Perm ↥t.val → I
  visible : ∀ g v, v ∈ t.val ↔ (σ (b g) v).val < d
  rank : ∀ g (v : ↥t.val), σ (b g) v.val = Fin.castLE hk (a (g v))

def orbit (hc : completeList σ hk) (t : SetD k d) : Orbit σ hk t := by
  let a := Fintype.equivFinOfCardEq ((Fintype.card_coe t.val).trans (mem_powersetCard.mp t.property).2)
  choose b hb he using fun g : Equiv.Perm ↥t.val => hc t (g.trans a)
  exact ⟨a,b,hb,he⟩

variable (A : Orbit σ hk t) {i j o : ↥t.val}

omit [Fintype S] in
theorem parity_free (hg : bySet σ d group) (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o) :
    table (countsBy σ d group) (altVec i j o A.b) = 0 := by
  ext x
  rw [alt_map,Pi.zero_apply]
  simp only [table_col,col]
  cases x with
  | none => exact alt_const _
  | some x =>
    obtain ⟨q,v,z⟩ := x
    have hh (g : Equiv.Perm ↥t.val) : group (A.b g) = group (A.b 1) :=
      hg _ _ (fun w => (A.visible g w).symm.trans (A.visible 1 w))
    by_cases hv : v ∈ t.val
    · let F (w : ↥t.val) : ℝ :=
        ((if group (A.b 1) = q ∧ Fin.castLE hk (A.a w) = z ∧ z.val < d then 1 else 0 : ℚ):ℝ)
      have he (g) : (countsBy σ d group (some (q,v,z)) (A.b g):ℝ) = F (g ⟨v,hv⟩) := by
        simp only [countsBy,hh g,show σ (A.b g) v = _ from A.rank g ⟨v,hv⟩,F]
      simp_rw [he]
      exact alt_one h hi hj F _
    · have he (g) : (countsBy σ d group (some (q,v,z)) (A.b g):ℝ) = 0 := by
        have hn : ¬ (group (A.b g) = q ∧ σ (A.b g) v = z ∧ z.val < d) :=
          fun ⟨_,ha,hl⟩ => hv ((A.visible _ v).mpr (ha.symm ▸ hl))
        simp [countsBy,hn]
      simp_rw [he]
      exact alt_const _

omit [Fintype I] in
theorem orbit_cmp (hs : strictList p d u) (v w : ↥t.val) (g : Equiv.Perm ↥t.val) :
    (localSign p u (σ (A.b g) v.val) (σ (A.b g) w.val):ℝ) =
      cmp (fun x => τ p u (Fin.castLE hk (A.a x))) (g v) (g w) := by
  rw [local_cmp _ _ _ _ (hs.1 _ ((A.visible g _).mp v.property))
    (hs.1 _ ((A.visible g _).mp w.property)),A.rank,A.rank]
  rfl

theorem parity_response (hg : bySet σ d group) (hp : tailConst p d u)
    (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o)
    {G : Vec I →ₗ[ℝ] Vec (Pair k)} (hG : valid (differences (laws σ p)) G)
    (e : Pair k) (hv : left e ∈ t.val ∨ right e ∈ t.val) (hs : strictList p d u) :
    G (altVec i j o A.b) e = alt i j o (fun g =>
      (localSign p u (σ (A.b g) (left e)) (σ (A.b g) (right e)):ℝ)) := by
  have he (g) : G (Pi.single (A.b g) 1) e =
      table (baseline σ p) (Pi.single (A.b g) 1) e := by
    have hz : differences (laws σ p) e (A.b g) ≠ 0 := fun h =>
      (show ¬(left e ∉ t.val ∧ right e ∉ t.val) by tauto) ((ties hp hs _ (A.visible g) e).mp h)
    exact mul_left_cancel₀ hz ((hG e (A.b g)).2.trans ((canonical σ p).1 e (A.b g)).2.symm)
  rw [alt_map]
  simp_rw [he]
  rw [← alt_map,internalTable_free σ group hp _ (parity_free A hg h hi hj),alt_map]
  simp only [table_col,col,internalTable]
omit [Fintype I] in
theorem parity_main (hs : strictList p d u) (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o) :
    alt i j o (fun g =>
      (localSign p u (σ (A.b g) i.val) (σ (A.b g) j.val):ℝ)) ≠ 0 := by
  let f (v : ↥t.val) := τ p u (Fin.castLE hk (A.a v))
  have hf : Function.Injective f := by
    intro v w hv
    simp only [f,τ,inv_inj,sub_left_inj] at hv
    exact A.a.injective (Fin.castLE_injective hk (hs.2 _ _ (A.a v).isLt (A.a w).isLt hv))
  simp_rw [orbit_cmp A hs i j]
  refine alt_both h hi hj (cmp f) ?_ ?_
  · intro v w
    unfold cmp;split_ifs <;> linarith
  · intro v w hv
    rcases lt_or_gt_of_ne (hf.ne hv) with hh|hh <;> simp [cmp,hh,hh.not_gt]

omit [Fintype I] in
theorem parity_other (hp : tailConst p d u) (hs : strictList p d u)
    (h : i ≠ j) (hi : i ≠ o) (hj : j ≠ o) (v w : Fin k)
    (hv : v ≠ o.val) (hw : w ≠ o.val)
    (hfar : (v ≠ i.val ∧ v ≠ j.val) ∨ (w ≠ i.val ∧ w ≠ j.val)) :
    alt i j o (fun g =>
      (localSign p u (σ (A.b g) v) (σ (A.b g) w):ℝ)) = 0 := by
  by_cases ht : v ∈ t.val ∧ w ∈ t.val
  · let V : ↥t.val := ⟨v,ht.1⟩
    let W : ↥t.val := ⟨w,ht.2⟩
    let f (v : ↥t.val) := τ p u (Fin.castLE hk (A.a v))
    have he (g) : (localSign p u (σ (A.b g) v) (σ (A.b g) w):ℝ) =
        cmp f (g V) (g W) := orbit_cmp A hs V W g
    simp_rw [he]
    rcases hfar with ⟨a,b⟩|⟨a,b⟩
    · exact alt_fixed h hi hj (v := V) (fun h => a (congrArg Subtype.val h))
        (fun h => b (congrArg Subtype.val h)) (fun h => hv (congrArg Subtype.val h)) (cmp f) W
    · exact alt_fixed h hi hj (v := W) (fun h => a (congrArg Subtype.val h))
        (fun h => b (congrArg Subtype.val h)) (fun h => hw (congrArg Subtype.val h))
        (fun a b => cmp f b a) V
  · have he (g) : localSign p u (σ (A.b g) v) (σ (A.b g) w) = 0 := by
      rw [A.visible g v,A.visible g w,not_and_or] at ht
      exact local_missing _ _ _ _ (ht.imp (fun h => hp _ (le_of_not_gt h)) (fun h => hp _ (le_of_not_gt h)))
    simp_rw [he]
    exact alt_const _

#print axioms parity_free
#print axioms parity_response
#print axioms parity_main
#print axioms parity_other
end Wd
end Certificate