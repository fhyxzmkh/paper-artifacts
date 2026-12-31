import V8Math.QueryStrategy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m r : ℕ} {ε L : ℝ}

def nullStrategy (N m : ℕ) : QueryStrategy N m where
  seed := noSeed
  policy := ⟨fun _ => 0,measurable_const,fun _ _ _ _ _ => rfl⟩
  decode := fun _ => 0
  meas := measurable_const

theorem nullStrategy_fits (N m r : ℕ) : (nullStrategy N m).Fits r :=
  ⟨{ count := fun _ _ => 0
     meas := fun _ => measurable_const
     start := fun _ => rfl
     bounded := fun _ _ => Nat.zero_le _
     grows := fun _ _ => le_rfl
     before := fun _ _ _ _ _ => ⟨rfl,fun _ _ => rfl⟩
     done := fun _ _ _ => rfl }⟩

def strategyRisks (A : QueryStrategy N m → Prop) (ε : ℝ) :=
  {v | ∃ q, A q ∧ v = q.risk ε}

def batchMinimax (N m r : ℕ) (ε : ℝ) :=
  sInf (strategyRisks (N := N) (m := m) (fun q => q.Fits r) ε)

def subsetMinimax (N m r : ℕ) (ε : ℝ) :=
  sInf (strategyRisks (N := N) (m := m) (fun q => q.Fits r ∧ q.Subsets) ε)

def adaptiveMinimax (N m : ℕ) (ε : ℝ) :=
  sInf (strategyRisks (N := N) (m := m) (fun _ => True) ε)

def individualMinimax (N : ℕ) (ε : ℝ) :=
  recordMinimax (fun P => copies P N) (fun μ P => InBand μ ε P)

theorem strategy_bdd (A : QueryStrategy N m → Prop) (ε : ℝ) :
    BddBelow (strategyRisks A ε) := by
  refine ⟨0,?_⟩
  rintro _ ⟨q,_,rfl⟩
  exact q.risk_nn ε

theorem batch_le {q : QueryStrategy N m} (h : q.Fits r) (ε : ℝ) :
    batchMinimax N m r ε ≤ q.risk ε :=
  csInf_le (strategy_bdd _ _) ⟨q,h,rfl⟩

theorem subset_le {q : QueryStrategy N m} (h : q.Fits r) (hs : q.Subsets) (ε : ℝ) :
    subsetMinimax N m r ε ≤ q.risk ε :=
  csInf_le (strategy_bdd _ _) ⟨q,⟨h,hs⟩,rfl⟩

theorem batch_lower (h : ∀ q : QueryStrategy N m, q.Fits r → L ≤ q.risk ε) :
    L ≤ batchMinimax N m r ε := by
  refine le_csInf ⟨_,_,nullStrategy_fits N m r,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem batch_le_subset (N m r : ℕ) (ε : ℝ) :
    batchMinimax N m r ε ≤ subsetMinimax N m r ε := by
  refine le_csInf ⟨_,_,⟨nullStrategy_fits N m r,fun _ _ _ => Or.inl rfl⟩,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact batch_le hq.1 _

theorem batch_all (N m : ℕ) (ε : ℝ) : batchMinimax N m m ε = adaptiveMinimax N m ε := by
  have h : (fun q : QueryStrategy N m => q.Fits m) = fun _ => True :=
    funext fun q => propext ⟨fun _ => trivial,fun _ => ⟨BatchCalendar.everyRow q.policy⟩⟩
  rw [batchMinimax,h]
  rfl

end
end V8.RealModel
