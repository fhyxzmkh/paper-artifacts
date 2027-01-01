import RankIsolation
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {d : ℕ} {S : Type} [Fintype S]

theorem linear_bound_lists (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u)
    (group : ListD k d → S) (hg : bySet (listRanks hk) d group) :
    let M := countsBy (listRanks hk) d group
    let y := differences (laws (listRanks hk) p)
    (d-2)*(2*k-d-1) ≤ 2 * rankCost M y := by
  intro M y
  obtain ⟨U,_,_,hu⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset (Fin k))) (show (∅ : Finset (Fin k)).card ≤ d-1 by simp)
      (by rw [card_fin];omega)
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨G,hG,hr⟩ := rank_attained M y (separated hk hd hp hs)
  rw [stacked,Nat.add_sub_cancel_left] at hr
  have hh := diagonal_rank M G (kept U o)
    (isolate_edge hd hu ho (ranks_complete hk) hg hp hs hG)
  rw [hr] at hh
  have hc := kept_card ho
  rw [hu] at hc
  have hr' : ((k-1).choose 2:ℝ) ≤ (rankCost M y:ℝ) + ((k-(d-1)).choose 2:ℝ) := by
    exact_mod_cast (show (k-1).choose 2 ≤ rankCost M y + (k-(d-1)).choose 2 by rw [← hc]; exact Nat.add_le_add_right hh _)
  rw [choose_pair_real,choose_pair_real,Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : d-1 ≤ k),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hr'
  suffices ((d-2:ℕ):ℝ) * ((2*k-d-1:ℕ):ℝ) ≤ 2 * (rankCost M y:ℝ) by exact_mod_cast this
  rw [Nat.cast_sub (by omega : 2 ≤ d),Nat.cast_sub (by omega : 1 ≤ 2*k-d),
    Nat.cast_sub (by omega : d ≤ 2*k)]
  push_cast
  linarith

#print axioms linear_bound_lists
end Wd
end Certificate