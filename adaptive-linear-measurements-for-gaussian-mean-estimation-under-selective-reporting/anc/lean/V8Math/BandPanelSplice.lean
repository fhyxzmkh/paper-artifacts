import V8Math.BandPanelCoverage
import V8Math.QueryBudgetPad
import V8Math.TargetBudget

set_option autoImplicit false
set_option maxRecDepth 5000
namespace V8.RealModel
noncomputable section

theorem batch_query_antitone (N r : ℕ) (ε : ℝ) :
    Antitone (fun m => batchMinimax N m r ε) := by
  intro m M h
  apply batch_lower
  intro q hq
  have hp := batch_le (q.padQueries_fits hq h) ε
  rw [q.padQueries_risk h] at hp
  exact hp

theorem band_expanded_queries_eq {p q m : ℕ} (hq : 0 < q) :
    bandExpandedQueries p q m = ⌈(p:ℝ)/q*m⌉₊ := by
  let a := p*m+q-1
  let b := a/q
  have h₀ : b*q ≤ a := Nat.div_mul_le_self _ _
  have h₁ : a < (b+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self b)
  have hd : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₂ : p*m ≤ b*q := by
    rw [Nat.add_mul, Nat.one_mul] at h₁
    dsimp [a] at h₁
    omega
  have hb : ⌈(p:ℝ)/q*m⌉₊ ≤ b := by
    apply Nat.ceil_le.mpr
    have h₂' : (p:ℝ)*m ≤ (b:ℝ)*q := by exact_mod_cast h₂
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).2 h₂'
  refine le_antisymm ?_ hb
  change b ≤ _
  by_contra! h
  have h₃ : (⌈(p:ℝ)/q*m⌉₊+1)*q ≤ b*q := Nat.mul_le_mul_right _ (by omega)
  have h₄ : p*m ≤ ⌈(p:ℝ)/q*m⌉₊*q := by
    let y : ℝ := (p:ℝ)/q*m
    have hreal : (p:ℝ)*m ≤ (⌈y⌉₊:ℝ)*q := by
      calc
        (p:ℝ)*m = y*q := by dsimp [y]; field_simp
        _ ≤ (⌈y⌉₊:ℝ)*q := mul_le_mul_of_nonneg_right (Nat.le_ceil y) hd.le
    exact_mod_cast hreal
  have h₅ : p*m+q ≤ (⌈(p:ℝ)/q*m⌉₊+1)*q := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right h₄ _
  dsimp [a] at h₀
  omega

private def firstA : BandTableRow := bandPanelA.head (by decide)
private def lastA : BandTableRow := bandPanelA.getLast (by decide)
private def middleA : List BandTableRow := bandPanelA.tail.dropLast
private def firstB : BandTableRow := bandPanelB.head (by decide)
private def lastB : BandTableRow := bandPanelB.getLast (by decide)
private def middleB : List BandTableRow := bandPanelB.tail.dropLast

private theorem splitA : bandPanelA = firstA :: (middleA ++ [lastA]) := rfl
private theorem splitB : bandPanelB = firstB :: (middleB ++ [lastB]) := rfl

theorem band_A_covers_target {x : ℝ} (hlo : 0.01736 ≤ x) (hhi : x ≤ 0.02144) :
    ∃ r ∈ bandPanelA, (r.upperMillionths:ℝ)/1000000 ≤ x ∧ x ≤ (r.lowerMillionths:ℝ)/1000000 := by
  have h := band_panel_A_adjacent.1
  rw [splitA] at h
  obtain ⟨r,hr,h₀,h₁⟩ := band_interval_cover h (target:=1000000*x)
    (by change (17352:ℝ) ≤ 1000000*x; linarith only [hlo])
    (by change 1000000*x ≤ (21441:ℝ); linarith only [hhi])
  rw [← splitA] at hr
  exact ⟨r,hr,by linarith only [h₀],by linarith only [h₁]⟩

theorem band_B_covers_target {x : ℝ} (hlo : 0.01736 ≤ x) (hhi : x ≤ 0.01760) :
    ∃ r ∈ bandPanelB, (r.upperMillionths:ℝ)/1000000 ≤ x ∧ x ≤ (r.lowerMillionths:ℝ)/1000000 := by
  have h := band_panel_B_adjacent
  rw [splitB] at h
  obtain ⟨r,hr,h₀,h₁⟩ := band_interval_cover h (target:=1000000*x)
    (by change (17352:ℝ) ≤ 1000000*x; linarith only [hlo])
    (by change 1000000*x ≤ (17611:ℝ); linarith only [hhi])
  rw [← splitB] at hr
  exact ⟨r,hr,by linarith only [h₀],by linarith only [h₁]⟩

theorem band_A_covers_budget {m : ℕ} (hlo : 100000 ≤ m) (hhi : m ≤ 600000) :
    ∃ r ∈ bandPanelA, ∃ s ∈ bandPanelA,
      r.Adjacent s ∧ r.EqualBudgetAdjacent s ∧ s.queries ≤ m ∧ m ≤ r.queries := by
  have hBoth (rows : List BandTableRow) (ha : rows.IsChain BandTableRow.Adjacent)
      (he : rows.IsChain BandTableRow.EqualBudgetAdjacent) :
      rows.IsChain (fun r s => r.Adjacent s ∧ r.EqualBudgetAdjacent s) := by
    induction rows with
    | nil => exact List.IsChain.nil
    | cons r rows ih =>
      cases rows with
      | nil => exact List.IsChain.singleton r
      | cons s rows =>
        exact List.isChain_cons_cons.mpr
          ⟨⟨(List.isChain_cons_cons.mp ha).1,(List.isChain_cons_cons.mp he).1⟩,
            ih (List.isChain_cons_cons.mp ha).2 (List.isChain_cons_cons.mp he).2⟩
  have h := hBoth bandPanelA band_panel_A_adjacent.1 band_panel_A_adjacent.2
  rw [splitA] at h
  obtain ⟨r,hr,s,hs,hPair,h₀,h₁⟩ := band_integer_cover h
    (show m ≤ firstA.queries from hhi.trans (by decide))
    (show lastA.queries ≤ m from hlo)
  rw [← splitA] at hr hs
  exact ⟨r,hr,s,hs,hPair.1,hPair.2,h₀,h₁⟩

theorem band_B_covers_budget {m : ℕ} (hlo : 532000 ≤ m) (hhi : m ≤ 600000) :
    ∃ r ∈ bandPanelB, ∃ s ∈ bandPanelB, r.Adjacent s ∧ s.queries ≤ m ∧ m ≤ r.queries := by
  have h := band_panel_B_adjacent
  rw [splitB] at h
  obtain ⟨r,hr,s,hs,hPair,h₀,h₁⟩ := band_integer_cover h
    (show m ≤ firstB.queries from hhi.trans (by decide))
    (show lastB.queries ≤ m from (by decide : lastB.queries ≤ 532000).trans hlo)
  rw [← splitB] at hr hs
  exact ⟨r,hr,s,hs,hPair,h₀,h₁⟩

private theorem targetQueryBudget_finite_of_risk {N r m : ℕ} {ε δ : ℝ} (hm : m ≤ N)
    (h : batchMinimax N m r ε ≤ δ^2) :
    ∃ b : ℕ, targetQueryBudget N r ε δ = (b:WithTop ℕ) ∧ b ≤ m := by
  let feasible := fun k => k ≤ N ∧ batchMinimax N k r ε ≤ δ^2
  let _ : DecidablePred feasible := fun k => Classical.propDecidable (feasible k)
  have hex : ∃ k, feasible k := ⟨m,hm,h⟩
  refine ⟨Nat.find hex,?_,Nat.find_min' hex ⟨hm,h⟩⟩
  change leastBudget feasible = _
  rw [leastBudget,dite_eq_left hex]

theorem band_actual_target_ratio {N : ℕ} {ε δ q : ℝ} (hq : 0 < q) {r : BandTableRow}
    (hN : r.queries ≤ N)
    (ht₀ : (r.upperMillionths:ℝ)/1000000 ≤ δ^2)
    (ht₁ : δ^2 ≤ (r.lowerMillionths:ℝ)/1000000)
    (hupper : batchMinimax N r.queries 2 ε < (r.upperMillionths:ℝ)/1000000)
    (hlower : (r.lowerMillionths:ℝ)/1000000 <
      batchMinimax N ⌈q*(r.queries:ℝ)⌉₊ 1 ε) :
    ∃ m₁ m₂ : ℕ, targetQueryBudget N 1 ε δ = (m₁:WithTop ℕ) ∧
      targetQueryBudget N 2 ε δ = (m₂:WithTop ℕ) ∧ (m₂:ℝ) < (1/q)*(m₁:ℝ) := by
  have h₂ := hupper.le.trans ht₀
  obtain ⟨m₂,hm₂,_⟩ := targetQueryBudget_finite_of_risk hN h₂
  have h1N : batchMinimax N N 1 ε ≤ δ^2 := by
    rw [batch_fixed, fixed_individual]
    exact (individual_le_batch N r.queries 2 ε).trans h₂
  obtain ⟨m₁,hm₁,_⟩ := targetQueryBudget_finite_of_risk le_rfl h1N
  refine ⟨m₁,m₂,hm₁,hm₂,band_target_ratio (R₂:=fun k => batchMinimax N k 2 ε) (batch_query_antitone N 1 ε) hq
    (targetQueryBudget_spec hm₁).2 ?_ ht₀ ht₁ hupper hlower⟩
  intro k hk
  have hk' : m₂ ≤ k ∨ k < m₂ := le_or_gt _ _
  rcases hk' with h | h
  · exact h
  · have hNk := h.le.trans (targetQueryBudget_spec hm₂).1
    have hB : targetQueryBudget N 2 ε δ ≤ (k:WithTop ℕ) :=
      leastBudget_le_iff.mpr ⟨k,le_rfl,hNk,hk⟩
    rw [hm₂] at hB
    exact_mod_cast hB

end
end V8.RealModel
