import V8Math.BandPanelSplice

set_option autoImplicit false
set_option maxRecDepth 5000
namespace V8.RealModel
noncomputable section

def bandUpperRows (N : ℕ) (panel : List BandTableRow) : Prop :=
  ∀ r ∈ panel, batchMinimax N r.queries 2 (1/2) < (r.upperMillionths:ℝ)/1000000

def bandExpandedLowerRows (N p q : ℕ) (panel : List BandTableRow) : Prop :=
  ∀ r ∈ panel, (r.lowerMillionths:ℝ)/1000000 <
    batchMinimax N (bandExpandedQueries p q r.queries) 1 (1/2)

def bandEqualLowerRows (N : ℕ) (panel : List BandTableRow) : Prop :=
  ∀ r ∈ panel, (r.equalBudgetLowerMillionths.getD 0:ℝ)/1000000 <
    batchMinimax N r.queries 1 (1/2)

private theorem band_row_available {N p q : ℕ} (hN : 1000000 ≤ N) (hq : 0 < q)
    (h : q ≤ p) {r : BandTableRow} (hr : r.Valid p q) : r.queries ≤ N := by
  refine le_trans ?_ (hr.2.2.2.2.2.trans hN)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hRatio : (1:ℝ) ≤ (p:ℝ)/q := (one_le_div hq').2 (by exact_mod_cast h)
  rw [band_expanded_queries_eq hq]
  have hc : (r.queries:ℝ) ≤ ⌈((p:ℝ)/q)*(r.queries:ℝ)⌉₊ := by
    calc
      _ = (1:ℝ)*r.queries := by rw [one_mul]
      _ ≤ (p:ℝ)/q*r.queries := mul_le_mul_of_nonneg_right hRatio (Nat.cast_nonneg _)
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hc

theorem band_targets_from_rows {N : ℕ} (hN : 1000000 ≤ N)
    (haU : bandUpperRows N bandPanelA) (haL : bandExpandedLowerRows N 5 4 bandPanelA)
    (hbU : bandUpperRows N bandPanelB) (hbL : bandExpandedLowerRows N 10 7 bandPanelB) :
    (∀ δ : ℝ, δ^2 ∈ Set.Icc (0.01736:ℝ) 0.02144 →
      ∃ m₁ m₂ : ℕ, targetQueryBudget N 1 (1/2) δ = (m₁:WithTop ℕ) ∧
        targetQueryBudget N 2 (1/2) δ = (m₂:WithTop ℕ) ∧ (m₂:ℝ) < 0.8*(m₁:ℝ)) ∧
    (∀ δ : ℝ, δ^2 ∈ Set.Icc (0.01736:ℝ) 0.01760 →
      ∃ m₁ m₂ : ℕ, targetQueryBudget N 1 (1/2) δ = (m₁:WithTop ℕ) ∧
        targetQueryBudget N 2 (1/2) δ = (m₂:WithTop ℕ) ∧ (m₂:ℝ) < 0.7*(m₁:ℝ)) := by
  constructor
  · intro δ hδ
    obtain ⟨r,hr,hl,hu⟩ := band_A_covers_target hδ.1 hδ.2
    have hAvail := band_row_available hN (by decide) (by decide) (band_panel_A_rows r hr)
    have hL := haL r hr
    rw [band_expanded_queries_eq (by decide : 0 < 4)] at hL
    simpa only [Nat.cast_ofNat,show (1:ℝ)/(5/4)=0.8 by norm_num] using
      band_actual_target_ratio (q:=(5:ℝ)/4) (by norm_num) hAvail hl hu (haU r hr) hL
  · intro δ hδ
    obtain ⟨r,hr,hl,hu⟩ := band_B_covers_target hδ.1 hδ.2
    have hAvail := band_row_available hN (by decide) (by decide) (band_panel_B_rows r hr)
    have hL := hbL r hr
    rw [band_expanded_queries_eq (by decide : 0 < 7)] at hL
    simpa only [Nat.cast_ofNat,show (1:ℝ)/(10/7)=0.7 by norm_num] using
      band_actual_target_ratio (q:=(10:ℝ)/7) (by norm_num) hAvail hl hu (hbU r hr) hL

theorem band_budgets_from_rows {N : ℕ}
    (haU : bandUpperRows N bandPanelA) (haL : bandExpandedLowerRows N 5 4 bandPanelA)
    (haE : bandEqualLowerRows N bandPanelA)
    (hbU : bandUpperRows N bandPanelB) (hbL : bandExpandedLowerRows N 10 7 bandPanelB) :
    (∀ m : ℕ, 100000 ≤ m → m ≤ 600000 →
      batchMinimax N m 2 (1/2) <
        min (0.976*batchMinimax N m 1 (1/2)) (batchMinimax N ⌈(5:ℝ)/4*m⌉₊ 1 (1/2))) ∧
    (∀ m : ℕ, 532000 ≤ m → m ≤ 600000 →
      batchMinimax N m 2 (1/2) < batchMinimax N ⌈(10:ℝ)/7*m⌉₊ 1 (1/2)) := by
  have h₁ := batch_query_antitone N 1 (1/2)
  have h₂ := batch_query_antitone N 2 (1/2)
  constructor
  · intro m hm hM
    obtain ⟨r,hr,s,hs,hPair,hEqual,hlo,hhi⟩ := band_A_covers_budget hm hM
    have hL := haL r hr
    rw [band_expanded_queries_eq (by decide : 0 < 4)] at hL
    exact lt_min
      (by simpa only [show ((122:ℝ)/125)=0.976 by norm_num] using
        band_adjacent_equal_budget h₁ h₂ hEqual hlo hhi (haU s hs) (haE r hr))
      (band_adjacent_relative_budget h₁ h₂ (q:=(5:ℝ)/4) (by norm_num) hPair hlo hhi (haU s hs) hL)
  · intro m hm hM
    obtain ⟨r,hr,s,hs,hPair,hlo,hhi⟩ := band_B_covers_budget hm hM
    have hL := hbL r hr
    rw [band_expanded_queries_eq (by decide : 0 < 7)] at hL
    exact band_adjacent_relative_budget h₁ h₂ (q:=(10:ℝ)/7) (by norm_num) hPair hlo hhi (hbU s hs) hL

theorem band_summary_from_rows {N : ℕ} (haU : bandUpperRows N bandPanelA)
    (haE : bandEqualLowerRows N bandPanelA) :
    batchMinimax N 268900 2 (1/2) < 0.018970 ∧ 0.019068 < batchMinimax N 353500 1 (1/2) := by
  let upper : BandTableRow :=
    ⟨210,26,200,150,26218,90,268900,14646,18970,19171,some 19644⟩
  let lower : BandTableRow :=
    ⟨280,26,205,150,24875,89,353500,14414,18397,18620,some 19068⟩
  have hU := haU upper (by decide)
  have hL := haE lower (by decide)
  change batchMinimax N 268900 2 (1/2) < (18970:ℝ)/1000000 at hU
  change (19068:ℝ)/1000000 < batchMinimax N 353500 1 (1/2) at hL
  constructor <;> linarith only [hU,hL]

end
end V8.RealModel
