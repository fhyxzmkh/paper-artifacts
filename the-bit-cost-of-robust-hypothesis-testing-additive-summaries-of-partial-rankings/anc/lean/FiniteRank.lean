import LinearBound
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {d : ℕ}

theorem dense_cap {α : ℝ} (hα : 0 < α) (hd : 3 ≤ d) (hk : d ≤ k)
    (hden : α * k ≤ (d:ℝ) - 2) :
    3 * ((k-d).choose 2:ℝ)^2 / (k.choose 2:ℝ) *
      (((k-1).choose 2:ℝ) / ((d-1).choose 2:ℝ))^2 ≤
      3 / α^4 * ((k-d:ℝ)^4 / (k:ℝ)^2) := by
  have h1 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (0:ℝ) < k := by linarith
  have hB : (k:ℝ)^2 / 4 ≤ (k.choose 2:ℝ) := by
    rw [choose_pair_real];nlinarith
  have hD : ((k-1).choose 2:ℝ) / ((d-1).choose 2:ℝ) ≤ 1/α^2 := by
    have h4 : (0:ℝ) < ((d-1).choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ d-1)
    rw [div_le_div_iff₀ h4 (by positivity),one_mul,choose_pair_real,choose_pair_real,
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    have hh := mul_le_mul (show ((k:ℝ)-1)*α ≤ d-1 by nlinarith)
      (show ((k:ℝ)-1-1)*α ≤ d-1-1 by nlinarith)
      (mul_nonneg (by linarith) hα.le) (by linarith)
    linarith
  have hc : ((k-d).choose 2:ℝ) ≤ (k-d:ℝ)^2 / 2 := by
    rw [choose_pair_real,Nat.cast_sub hk];nlinarith
  calc
    _ ≤ 3 * ((k-d:ℝ)^2 / 2)^2 / ((k:ℝ)^2 / 4) * (1/α^2)^2 := by
      gcongr
    _ = _ := by field_simp;ring

theorem finite_rank_lists (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u)
    {S : Type} [Fintype S] (group : ListD k d → S) (hg : bySet (listRanks hk) d group) :
    let M := countsBy (listRanks hk) d group
    let y := differences (laws (listRanks hk) p)
    let D := (k-1).choose 2
    (d-2)*(2*k-d-1) ≤ 2 * rankCost M y ∧
    rankCost M y ≤ rationalRank M y ∧ rationalRank M y ≤ D ∧
    ((D - rankCost M y : ℕ):ℝ) ≤ 3 * ((k-d).choose 2:ℝ)^2 / (k.choose 2:ℝ) *
        ((D:ℝ) / ((d-1).choose 2:ℝ))^2 ∧
    ∀ α : ℝ, 0 < α → α * k ≤ (d:ℝ) - 2 →
      ((D - rankCost M y : ℕ):ℝ) ≤ 3 / α^4 * ((k-d:ℝ)^4 / (k:ℝ)^2) := by
  obtain ⟨h1,h2,h3⟩ := saving_cap_lists hd hk p u hp hs group hg
  exact ⟨linear_bound_lists hd hk p u hp hs group hg,h1,h2,h3,
    fun _ ha h => h3.trans (dense_cap ha hd hk h)⟩

#print axioms finite_rank_lists
end Wd
end Certificate