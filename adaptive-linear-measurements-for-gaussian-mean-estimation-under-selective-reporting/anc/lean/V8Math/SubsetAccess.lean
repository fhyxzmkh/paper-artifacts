import V8Math.CapRename

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K S : Type} [MeasurableSpace S] {n : ℕ}

def SubsetPlan (d : LinearPlan I K S) : Prop :=
  ∀ s a k i, (d.first s k i = 0 ∨ d.first s k i = 1) ∧
    (d.next (s,a) k i = 0 ∨ d.next (s,a) k i = 1)

def atHistory (d : LinearPlan I K S) (s : S) (a : K → ℝ) (k : K) (i : I) :=
  d.first s k i+d.next (s,a) k i

theorem cap_subset (n : ℕ) (ε : ℝ) : SubsetPlan (capProcedure n ε S) := by
  intro s a k i
  have hp (j : Fin 8) (l : Fin 3) : capPairRow n j l i = 0 ∨ capPairRow n j l i = 1 := by
    rcases i with i|⟨_,_,_⟩
    · exact Or.inl rfl
    · simp only [capPairRow]
      split <;> simp
  rcases k with (_|j)|j
  · refine ⟨?_,Or.inl rfl⟩
    cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine ⟨?_,Or.inl rfl⟩
    rcases i with i|⟨r,l,b⟩
    · exact Or.inl (by simp [capProcedure,capFirst,capPairRow])
    · by_cases h : r = j
      · subst r
        fin_cases l <;> simp [capProcedure,capFirst,capPairRow]
      · simp [capProcedure,capFirst,capPairRow,h]
  · refine ⟨Or.inl rfl,?_⟩
    change (capNext n a (.inr j) i = 0 ∨ capNext n a (.inr j) i = 1)
    rw [capNext]
    split <;> exact hp _ _

theorem cap_history_pair (f : Fin n → Fin n) (ε : ℝ) (s : S) (a : CapSlot → ℝ) :
    WithinPairs (groupMate f) (atHistory (capProcedure n ε S) s a) := by
  intro j i
  have hp (k : Fin 8) (l : Fin 3) :
      capPairRow n k l (groupMate f i) = capPairRow n k l i := by
    rcases i with i|⟨r,t,b⟩ <;> rfl
  have ht : capPilotRow n (groupMate f i) = capPilotRow n i := by
    cases i <;> rfl
  rcases j with (_|j)|j <;>
    simp [atHistory,capProcedure,capFirst,capNext,ite_apply,hp,ht]

theorem cap_history_half (hn : 2 ≤ n) (ε : ℝ) (s : S) (a : CapSlot → ℝ) :
    HalfCap (atHistory (capProcedure n ε S) s a) := by
  have h (i : Fin n) := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; exact hn) i
  exact withinPairs_halfCap (groupMate_free (fun i => (h i).choose_spec))
    (cap_history_pair (fun i => (h i).choose) ε s a)

theorem subset_rename {J L : Type} (e : I ≃ J) (u : K ≃ L)
    {d : LinearPlan J L S} (hd : SubsetPlan d) : SubsetPlan (renamePlan e u d) :=
  fun s a k i => hd s (relabel u a) (u k) (e i)

end
end V8.RealModel
