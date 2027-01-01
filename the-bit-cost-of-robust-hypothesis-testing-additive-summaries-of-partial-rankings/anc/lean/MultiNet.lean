import DirectionNet
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k d h : ℕ} {S : Type} [Fintype S]

def box (U : Finset (Fin k)) (x : Vec (Pair k)) :=
  (∀ o : Fin k, x ∈ (incidence left right o).ker) ∧ (∀ e, |x e| ≤ 1) ∧
  ∀ e, left e ∉ U ∨ right e ∉ U → x e = 0

def tests (U : Finset (Fin k)) (v : Vec (Fin h)) (A : Fin h → Vec (Pair k)) (a b : ℝ) :=
  (∃ x, box U x ∧ a ≤ pairing v (probes A x)) ∧
    ∀ x, box U x → pairing v (probes A x) ≤ b

def targets (A : Fin h → Vec (Pair k)) (t : ℝ) :=
  ∀ p : Perm k, radius (probes A (vecOrder left right p)) ≤ t

theorem list_target (hd : 3 ≤ d) (hk : d ≤ k) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (hs : strictList p d u)
    {A : Fin h → Vec (Pair k)} {t : ℝ} (ht : targets A t)
    (i : ListD k d) (v : Vec (Fin h)) (hv : radius v = 1) :
    pairing v (probes A (col (residual (listRanks hk) p) i)) ≤ t := by
  have hn := separated hk hd hp hs
  obtain ⟨o,ho⟩ := pair_star (show 0 < k by omega)
  let P := problem (listRanks hk) (fun _ => ()) hp o hn
  let G : GraphModel P left right := ⟨o,ho,by rw [Fintype.card_fin];exact pair_card k,rfl⟩
  obtain ⟨hr,_⟩ := model_conditions (listRanks hk) (fun _ => ()) hp o hn
  obtain ⟨q,r,he⟩ := two_completions G (simple_pairs k) hr i
  have hw (w) : pairing v (probes A (vecOrder left right w)) ≤ t := by
    apply (le_abs_self _).trans
    apply (rad_cs _ _).trans
    rw [hv,one_mul];exact ht w
  change pairing v (probes A (col P.R i)) ≤ t
  rw [he,map_smul,map_add,map_smul,map_add,smul_eq_mul]
  linarith [hw q,hw r]

theorem save_from_net (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u) (group : ListD k d → S)
    {N : Finset (Vec (Fin h))} {η a b t : ℝ} (hn : cover N η)
    (hη : η < 1) (he : 0 ≤ η) (hb : 0 ≤ b) (gap : t < a - η * (b / (1-η)))
    (A : Fin h → Vec (Pair k)) (ht : targets A t)
    (hc : ∀ U : Finset (Fin k), U.card = k-d → ∀ v ∈ N, tests U v A a b) :
    rationalRank (countsBy (listRanks hk) d group) (differences (laws (listRanks hk) p))
      + h ≤ (k-1).choose 2 := by
  refine (multi_lists hd hk p u hp hs group (A := A) ?_).2
  intro i x hx
  let U := (shownSet i)ᶜ
  have hu : U.card = k-d := by
    unfold U shownSet
    rw [card_compl,card_image_of_injective _ i.injective,card_univ,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨z,hz,h⟩ := net_direction hn hη he hb gap (box U) A (fun v hv => (hc U hu v hv).1)
    (fun v hv => (hc U hu v hv).2) _ (list_target hd hk hp hs ht i) x hx
  refine ⟨z,hz.1,hz.2.1,fun e ha => hz.2.2 e ?_,h⟩
  simpa [U,shownSet,ranks_shown] using ha

#print axioms list_target
#print axioms save_from_net
end Wd
end Certificate