import RankFamilies
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I S : Type} [Fintype I] [Fintype S] {k d : ℕ}

variable [Nonempty I]

def rotating {σ : I → Perm k} {group : I → S} {p : Fin k → ℝ} {u : ℝ}
    (hd : 3 ≤ d) {hdk : d ≤ k} (hp : tailConst p d u)
    (hc : completeList σ hdk) (hs : strictList p d u) (hg : bySet σ d group)
    (root : Fin k) (hn : ∀ e, 0 < mass (differences (laws σ p) e)) :
    Ballots (problem σ group hp root hn) left right
      (uniformDesign (Fin k) d hd (by simpa using hdk)) := by
  letI : NeZero d := ⟨by omega⟩
  let A := fun (f : Fin k → ℝ) (hf : Function.Injective f) (t : SetD k d) =>
    Classical.choice (cycles hc hs hf t)
  let b (f : Fin k → ℝ) (t : SetD k d) (v : Fin k) :=
    if hf : Function.Injective f then
      if hv : v ∈ t.val then (A f hf t).b ⟨v,hv⟩ else Classical.arbitrary I
    else Classical.arbitrary I
  have he (f) (hf : Function.Injective f) (t : SetD k d) (v : Fin k) (hv : v ∈ t.val) :
      b f t v = (A f hf t).b ⟨v,hv⟩ := by simp [b,hf,hv]
  refine ⟨(simple_pairs k).distinct, annihilate left right root,
    table (internalTable σ p u), internalTable_free σ group hp,b,?_,?_,?_⟩
  · intro f hf t v hv e
    rw [he f hf t v hv]
    exact ties hp hs _ ((A f hf t).shown _) e
  · intro f hf t v hv e
    rw [he f hf t v hv]
    rw [cycle_sign hp (A f hf t) ⟨v,hv⟩ e]
    split <;> rename_i h <;> simp [uniformDesign,h]
  · intro f hf t
    have hh : Function.Injective (-f) := fun _ _ h => hf (neg_injective h)
    change ∑ v ∈ t.val, col (countsBy σ d group) (b f t v) =
      ∑ v ∈ t.val, col (countsBy σ d group) (b (-f) t v)
    rw [← sum_coe_sort t.val,← sum_coe_sort t.val]
    simp only [he f hf t _ (Subtype.property _),he (-f) hh t _ (Subtype.property _)]
    exact same_cols (A f hf t) (A (-f) hh t) hg

theorem partial_lower {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∀ᶠ k : ℕ in atTop, ∀ {I S : Type} [Fintype I] [Nonempty I] [Fintype S]
      {d : ℕ} (σ : I → Perm k) (group : I → S) (p : Fin k → ℝ) (u : ℝ)
      (_hd : 3 ≤ d) (hk : d ≤ k),
      (k:ℝ)-d ≤ a * boundary k → tailConst p d u → strictList p d u →
      completeList σ hk → bySet σ d group →
      (∀ e, 0 < mass (differences (laws σ p) e)) →
      rankCost (countsBy σ d group) (differences (laws σ p)) = (k-1).choose 2 ∧
      rationalRank (countsBy σ d group) (differences (laws σ p)) = (k-1).choose 2 := by
  filter_upwards [lower_rank_from_ballots ha,eventually_gt_atTop (0:ℕ)] with k h hk
  intro I S _ _ _ d σ group p u hd hdk hsmall hp hs hc hg hn
  obtain ⟨root,hstar⟩ := pair_star hk
  let D := problem σ group hp root hn
  let G : GraphModel D left right := ⟨root,hstar,by rw [Fintype.card_fin]; exact pair_card k,rfl⟩
  exact h hd hdk hsmall G (simple_pairs k) (rotating hd hp hc hs hg root hn)

#print axioms rotating
#print axioms partial_lower
end Wd
end Certificate