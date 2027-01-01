import PartialLower
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I S : Type} [Fintype I] [Fintype S] {k d : ℕ}

/-- A ballot is the list of displayed labels, with no repetitions. -/
abbrev ListD (k d : ℕ) := Fin d ↪ Fin k

def listRanks (h : d ≤ k) (i : ListD k d) : Perm k :=
  (i.toEquivRange.symm.trans (Fin.castLEEmb h).toEquivRange).extendSubtype

theorem ranks_apply (h : d ≤ k) (i : ListD k d) (j : Fin d) :
    listRanks h i (i j) = Fin.castLE h j := by
  unfold listRanks
  rw [Equiv.extendSubtype_apply_of_mem _ _ (show i j ∈ Set.range i from ⟨j,rfl⟩)]
  change Fin.castLE h (i.toEquivRange.symm (i.toEquivRange j)) = Fin.castLE h j
  rw [Equiv.symm_apply_apply]

theorem ranks_shown (h : d ≤ k) (i : ListD k d) (v : Fin k) :
    (listRanks h i v).val < d ↔ ∃ j, i j = v := by
  constructor
  · intro hv
    refine ⟨⟨_,hv⟩,(listRanks h i).injective ?_⟩
    rw [ranks_apply];rfl
  · rintro ⟨j,rfl⟩
    rw [ranks_apply];exact j.isLt

theorem ranks_complete (h : d ≤ k) : completeList (listRanks h) h := by
  intro t a
  let i : ListD k d := a.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hi (j : ↥t.val) : i (a j) = j.val := by simp [i]
  refine ⟨i,?_,?_⟩
  · intro j
    rw [ranks_shown]
    exact ⟨fun hj => ⟨a ⟨j,hj⟩,hi _⟩,by rintro ⟨v,rfl⟩; exact (a.symm v).property⟩
  · intro j
    exact (congrArg (listRanks h i) (hi j)).symm.trans (ranks_apply _ _ _)

def shownSet (i : ListD k d) := univ.image i

theorem set_group (h : d ≤ k) : bySet (listRanks h) d shownSet := by
  intro i j he
  ext v
  simpa [ranks_shown,shownSet] using he v

theorem one_group (h : d ≤ k) : bySet (listRanks h) d (fun _ => ()) :=
  fun _ _ _ => rfl

theorem separated (h : d ≤ k) (hd : 3 ≤ d) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (hs : strictList p d u) (e : Pair k) :
    0 < mass (differences (laws (listRanks h) p) e) := by
  let z : Fin d := ⟨0, by omega⟩
  let i := (Fin.castLEEmb h).trans (Equiv.swap (Fin.castLE h z) (left e)).toEmbedding
  have hi : i z = left e := by simp [i]
  let t : SetD k d := ⟨shownSet i,mem_powersetCard.mpr
    ⟨subset_univ _,by simp [shownSet,card_image_of_injective _ i.injective]⟩⟩
  have ha (j) : j ∈ t.val ↔ (listRanks h i j).val < d := by
    simp [t,shownSet,ranks_shown]
  refine sum_pos' (fun _ _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr ?_⟩
  intro he
  exact ((ties hp hs i ha e).mp he).1 ((ha _).mpr ((ranks_shown _ _ _).mpr ⟨z,hi⟩))

/-- Two-sided bounds at the K^(3/4) scale for actual top-d lists.
The group can be constant or the displayed subset. -/
theorem first_saving_lists {a b : ℝ} (ha : a^4 < 2/Real.pi)
    (hb : 0 < b) (hb' : b^4 > 2*Real.pi) :
    ∀ᶠ k : ℕ in atTop, ∀ {d : ℕ} (_hd : 3 ≤ d) (hk : d ≤ k)
      (p : Fin k → ℝ) (u : ℝ), tailConst p d u → strictList p d u →
      ∀ {S : Type} [Fintype S] (group : ListD k d → S), bySet (listRanks hk) d group →
      let M := countsBy (listRanks hk) d group
      let y := differences (laws (listRanks hk) p)
      ((k:ℝ)-d ≤ a * boundary k →
        rankCost M y = (k-1).choose 2 ∧ rationalRank M y = (k-1).choose 2) ∧
      (b * boundary k ≤ (k:ℝ)-d →
        rankCost M y ≤ rationalRank M y ∧ rationalRank M y < (k-1).choose 2) := by
  filter_upwards [partial_lower ha,partial_upper hb hb'] with k hl hu
  intro d hd hk p u hp hs S _ group hg
  let : Nonempty (ListD k d) := ⟨Fin.castLEEmb hk⟩
  have hn := separated hk hd hp hs
  exact ⟨fun h => hl _ group p u hd hk h hp hs (ranks_complete hk) hg hn,
    fun h => hu _ group p u hk h hp hn⟩

#print axioms ranks_complete
#print axioms separated
#print axioms first_saving_lists
end Wd
end Certificate