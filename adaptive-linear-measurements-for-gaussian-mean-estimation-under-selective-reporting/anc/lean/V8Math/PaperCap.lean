import V8Math.PrescribedPair
import V8Math.SubsetAccess
import V8Math.CapUpper

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def capSlotsEquiv : Fin 17 ≃ CapSlot :=
  Fintype.equivOfCardEq ((Fintype.card_fin 17).trans cap_card_slot.symm)

def capWitness {N : ℕ} (C : (Fin 17 → Fin N → ℝ) → Prop) (ε : ℝ) : Prop :=
  ∃ d : LinearPlan (Fin N) (Fin 17) noSeed.space, SubsetPlan d ∧
    (∀ s a, C (atHistory d s a)) ∧ AllowedPlan C true d ∧
    sSup (planLosses noSeed d ε) ≤ capU N ε

def paperComparison {N p : ℕ} (C : (Fin p → Fin N → ℝ) → Prop)
    (D : (Fin 17 → Fin N → ℝ) → Prop) (ε g : ℝ) : Prop :=
  g*capScale ε < linearMinimax C false ε - linearMinimax D true ε ∧ capWitness D ε

def PaperCap : Prop :=
  ∀ (N p : ℕ) (ε E M g : ℝ), CapRange p E M g →
    0.001 ≤ ε → ε ≤ E → M ≤ (N:ℝ)*ε^2 →
    paperComparison (HalfCap (ι := Fin N) (κ := Fin p)) HalfCap ε g ∧
    (∀ f : Fin N → Fin N, Function.Involutive f → (∀ i, f i ≠ i) →
      paperComparison (WithinPairs (κ := Fin p) f) (WithinPairs f) ε g)

variable {n N p : ℕ} {ε E M g : ℝ}

theorem cap_witness {C : (Fin 17 → Fin N → ℝ) → Prop} (hc : N = n+48)
    (hp : PilotBand n ε) (e : Fin N ≃ CapSite n)
    (ha : ∀ s a, C (renameRows e capSlotsEquiv (atHistory (capProcedure n ε noSeed.space) s a))) :
    capWitness C ε := by
  let d := renamePlan e capSlotsEquiv (capProcedure n ε noSeed.space)
  have hh (s a) : C (atHistory d s a) := ha s (relabel capSlotsEquiv a)
  refine ⟨d,subset_rename _ _ (cap_subset n ε),hh,⟨fun z => hh z.1 (pilotAnswers d z),by simp⟩,?_⟩
  unfold d
  rw [rename_losses,capProcedure_worst,hc,Nat.cast_add,Nat.cast_ofNat]
  exact cap_upper_reduce hp.pos.le (cap_upper n ε hp.lo hp.hi hp.size)

theorem paper_cap_rows (hc : N = n+48) (hr : CapRange p E M g)
    (hx : 0.001 ≤ ε) (he : ε ≤ E) (hs : M ≤ (n+48:ℝ)*ε^2) :
    paperComparison (HalfCap (ι := Fin N) (κ := Fin p)) HalfCap ε g ∧
    (∀ f : Fin N → Fin N, Function.Involutive f → (∀ i, f i ≠ i) →
      paperComparison (WithinPairs (κ := Fin p) f) (WithinPairs f) ε g) := by
  obtain ⟨_,hE,hM,_⟩ := capRange_conditions hr
  have hp : PilotBand n ε := ⟨hx,he.trans hE,hM.trans hs⟩
  have hn : 2 ≤ n := by exact_mod_cast (by linarith only [hp.nmin] : (2:ℝ) ≤ n)
  obtain ⟨h₁,h₂⟩ := cap_statement n p ε E M g hr hx he hs
  constructor
  · let e : Fin N ≃ CapSite n := Fintype.equivOfCardEq (by rw [Fintype.card_fin,cap_card_site,hc])
    constructor
    · rw [half_minimax e (Equiv.refl (Fin p)),half_minimax e capSlotsEquiv]
      exact h₁
    · exact cap_witness hc hp e (fun s a => rename_half e _ (cap_history_half hn ε s a))
  · intro f hi hf
    obtain ⟨t,e,ht,ht',hm⟩ := prescribed_pair hc hi hf
    constructor
    · rw [pair_minimax e (Equiv.refl (Fin p)) hm,pair_minimax e capSlotsEquiv hm]
      exact h₂ t ht ht'
    · exact cap_witness hc hp e
        (fun s a => (rename_pairs e capSlotsEquiv hm _).mp (cap_history_pair t ε s a))

theorem paper_cap : PaperCap := by
  intro N p ε E M g hr hx he hs
  have hn : 1000000 ≤ N := by
    exact_mod_cast cap_enough_reports hr (Nat.cast_nonneg N) hx he hs
  have hc : N = (N-48)+48 := by omega
  refine paper_cap_rows hc hr hx he ?_
  have heq : (N:ℝ) = ((N-48:ℕ):ℝ)+48 := by exact_mod_cast hc
  rwa [← heq]

end
end V8.RealModel
