import RotationEnergy
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {d : ℕ}

theorem choose_pair_real (j : ℕ) :
    (j.choose 2 : ℝ) = (j:ℝ)*(j-1:ℝ)/2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.choose_succ_succ j 1,Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

theorem saving_algebra (hd : 3 ≤ d) (hk : d ≤ k) (h : ℝ)
    (he : (k*((d-1:ℝ)*(d-2:ℝ)):ℝ)^2 * h ≤
      3 * (k.choose 2:ℝ) * ((k-2:ℝ)*(k-d:ℝ)*((k-d:ℝ)-1))^2) :
    h ≤ 3 * ((k-d).choose 2:ℝ)^2 / (k.choose 2:ℝ) *
      (((k-1).choose 2:ℝ) / ((d-1).choose 2:ℝ))^2 := by
  simp only [choose_pair_real,Nat.cast_sub hk,Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one] at he ⊢
  have h1 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (0:ℝ) < k := by linarith
  have h4 : (0:ℝ) < k-1 := by linarith
  have h5 : (0:ℝ) < d-1 := by linarith
  have h6 : (0:ℝ) < (d:ℝ)-1-1 := by linarith
  field_simp
  apply le_of_mul_le_mul_left _ h3
  rw [show (d:ℝ)-1-1 = d-2 by ring, show (k:ℝ)-1-1 = k-2 by ring]
  generalize (k:ℝ) - d - 1 = x at *
  generalize (k:ℝ) - d = y at *
  generalize (k:ℝ) - 1 = z at *
  generalize (k:ℝ) - 2 = w at *
  generalize (d:ℝ) - 1 = q at *
  generalize (d:ℝ) - 2 = t at *
  linear_combination 2 * he

/-- Finite upper bound on both savings for the full alphabet of top-d lists.
The subtraction on the left is in the natural numbers. -/
theorem saving_cap_lists (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u)
    {S : Type} [Fintype S] (group : ListD k d → S) (hg : bySet (listRanks hk) d group) :
    let M := countsBy (listRanks hk) d group
    let y := differences (laws (listRanks hk) p)
    let D := (k-1).choose 2
    rankCost M y ≤ rationalRank M y ∧ rationalRank M y ≤ D ∧
      ((D - rankCost M y : ℕ):ℝ) ≤ 3 * ((k-d).choose 2:ℝ)^2 / (k.choose 2:ℝ) *
        ((D:ℝ) / ((d-1).choose 2:ℝ))^2 := by
  let : Nonempty (ListD k d) := ⟨Fin.castLEEmb hk⟩
  have hn := separated hk hd hp hs
  obtain ⟨root,hstar⟩ := pair_star (show 0 < k by omega)
  let P := problem (listRanks hk) group hp root hn
  have hw : finrank ℝ P.W = (k-1).choose 2 := by
    rw [show P.W = (incidence left right root).ker from rfl,
      cycle_dimension left right root hstar (by rw [Fintype.card_fin];exact pair_card k),Fintype.card_fin]
  obtain ⟨h1,h2⟩ := rank_chain P.baseline.1 (residual_mem P)
  refine ⟨h1,h2.trans_eq hw,saving_algebra hd hk _ ?_⟩
  let C := rotating hd hp (ranks_complete hk) hs hg root hn
  have R := rotations C
  rw [Fintype.card_fin] at R
  have hh := saving_from_rotations (l := left) (r := right) R (simple_pairs k)
  simp only [sub_sub_cancel,pair_card] at hh
  rw [← hw]
  exact hh

#print axioms saving_cap_lists
end Wd
end Certificate