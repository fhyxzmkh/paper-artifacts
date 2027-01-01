import RankEdges
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {I S : Type} [Fintype I] {d : ℕ} {σ : I → Perm k} {group : I → S}
  {hk : d ≤ k} {p : Fin k → ℝ} {u : ℝ}
  {U : Finset (Fin k)} {o : Fin k}

theorem edge_support (hu : U.card = d-1) (hd : 3 ≤ d) (hdk : d ≤ k)
    {e : Pair k} (he : kept U o e) :
    ∃ t : SetD k d, U ⊆ t.val ∧ left e ∈ t.val ∧ right e ∈ t.val := by
  have hc : (insert (left e) (insert (right e) U)).card ≤ d := by
    have ha := card_insert_le (left e) U
    have hb := card_insert_le (right e) U
    rcases he.2.2 with h|h
    · rw [insert_comm,insert_eq_of_mem h];omega
    · rw [insert_eq_of_mem h];omega
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ _) hc (by simpa using hdk)
  exact ⟨⟨T,mem_powersetCard.mpr ⟨subset_univ _,ht⟩⟩,fun v hv =>
    hT (mem_insert_of_mem (mem_insert_of_mem hv)),hT (mem_insert_self _ _),
    hT (mem_insert_of_mem (mem_insert_self _ _))⟩

theorem edge_far {e f : Pair k} (hne : f ≠ e) :
    (left f ≠ left e ∧ left f ≠ right e) ∨ (right f ≠ left e ∧ right f ≠ right e) := by
  have hs : Simple (@left k) right := simple_pairs k
  have ha := hs.distinct f
  have hb := hs.directed f e
  by_contra! h
  rcases eq_or_ne (left f) (left e) with he|he
  · exact hne (hs.unique _ _ he (h.2 (he ▸ ha.symm)))
  · have hh := h.1 he
    exact ha (hh.trans (h.2 (hb hh)).symm)

theorem isolate_edge [Fintype S] (hd : 3 ≤ d) (hu : U.card = d-1) (ho : o ∈ U)
    (hc : completeList σ hk) (hg : bySet σ d group) (hp : tailConst p d u)
    (hs : strictList p d u)
    {G : Vec I →ₗ[ℝ] Vec (Pair k)} (hG : valid (differences (laws σ p)) G)
    (e : Pair k) (he : kept U o e) :
    ∃ z, table (countsBy σ d group) z = 0 ∧ G z e ≠ 0 ∧
      ∀ f, kept U o f → f ≠ e → G z f = 0 := by
  obtain ⟨t,hT,hl,hr⟩ := edge_support hu hd hk he
  let A := orbit hc t
  let i : ↥t.val := ⟨left e,hl⟩
  let j : ↥t.val := ⟨right e,hr⟩
  let v : ↥t.val := ⟨o,hT ho⟩
  have h : i ≠ j := fun h => (simple_pairs k).distinct e (congrArg Subtype.val h)
  have h1 : i ≠ v := fun h => he.1 (congrArg Subtype.val h)
  have h2 : j ≠ v := fun h => he.2.1 (congrArg Subtype.val h)
  refine ⟨_,parity_free A hg h h1 h2,?_,?_⟩
  · rw [parity_response A hg hp h h1 h2 hG e (Or.inl hl) hs]
    exact parity_main A hs h h1 h2
  intro f hf hn
  rw [parity_response A hg hp h h1 h2 hG f (hf.2.2.imp (@hT _) (@hT _)) hs]
  exact parity_other A hp hs h h1 h2 _ _ hf.1 hf.2.1 (edge_far hn)

theorem diagonal_rank {J : Type} (M : J → I → ℚ) (G : Vec I →ₗ[ℝ] Vec E)
    (P : E → Prop)
    (h : ∀ e, P e → ∃ z, table M z = 0 ∧ G z e ≠ 0 ∧ ∀ f, P f → f ≠ e → G z f = 0) :
    Fintype.card {e // P e} ≤ finrank ℝ ((table M).ker.map G) := by
  let R : Vec E →ₗ[ℝ] Vec {e // P e} := LinearMap.pi fun e => LinearMap.proj e.val
  let W := (table M).ker.map G
  have hi (e : {e // P e}) (a : ℝ) : Pi.single e a ∈ W.map R := by
    obtain ⟨z,hz,hn,he⟩ := h e e.property
    have hw : G z ∈ W := ⟨z,hz,rfl⟩
    refine ⟨_,W.smul_mem (a / G z e.val) hw,?_⟩
    ext f
    change (a / G z e.val) * G z f.val = _
    by_cases hf : f = e
    · subst f;rw [Pi.single_eq_same,div_mul_cancel₀ _ hn]
    · rw [Pi.single_eq_of_ne hf,he _ f.property (fun h => hf (Subtype.ext h)),mul_zero]
  have hr : W.map R = ⊤ := by
    apply top_unique
    intro v _
    rw [← univ_sum_single v]
    exact Submodule.sum_mem _ fun i _ => hi i (v i)
  have hh := Submodule.finrank_map_le R W
  rw [hr,finrank_top] at hh
  simpa only [Vec,finrank_pi] using hh

#print axioms isolate_edge
#print axioms diagonal_rank
end Wd
end Certificate