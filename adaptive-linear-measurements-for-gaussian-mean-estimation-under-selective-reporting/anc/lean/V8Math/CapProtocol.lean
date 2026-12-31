import V8Math.LinearPlan

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

/-- The reports are indexed by n pilot subjects and 8 groups of 3 pairs.
    Bool selects the two members of a pair. A slot with no group is the pilot. -/
abbrev CapSite (n : ℕ) := Fin n ⊕ (Fin 8 × Fin 3 × Bool)
abbrev CapSlot := Option (Fin 8) ⊕ Fin 8

theorem cap_card_site (n : ℕ) : Fintype.card (CapSite n) = n + 48 := by
  simp [CapSite,Fintype.card_sum,Fintype.card_prod]

theorem cap_card_slot : Fintype.card CapSlot = 17 := by
  simp [CapSlot,Fintype.card_sum,Fintype.card_option]

def capPilotRow (n : ℕ) : CapSite n → ℝ
  | .inl _ => 1
  | .inr _ => 0

def capPairRow (n : ℕ) (j : Fin 8) (k : Fin 3) : CapSite n → ℝ
  | .inl _ => 0
  | .inr (r,s,_) => if r = j ∧ s = k then 1 else 0

def capFirst (n : ℕ) : CapSlot → CapSite n → ℝ
  | .inl none => capPilotRow n
  | .inl (some j) => capPairRow n j 0 + capPairRow n j 1
  | .inr _ => 0

def pilotOf (n : ℕ) (a : CapSlot → ℝ) := a (.inl none) / n

def fourTotal (a : CapSlot → ℝ) (j : Fin 8) := a (.inl (some j))

def centralGroup (n : ℕ) (a : CapSlot → ℝ) (j : Fin 8) : Prop :=
  |fourTotal a j - 4 * pilotOf n a| ≤ 1

instance centralGroup_decidable (n : ℕ) (a : CapSlot → ℝ) (j : Fin 8) :
    Decidable (centralGroup n a j) := by unfold centralGroup; infer_instance

def capNext (n : ℕ) (a : CapSlot → ℝ) : CapSlot → CapSite n → ℝ
  | .inl _ => 0
  | .inr j => if centralGroup n a j then capPairRow n j 2 else capPairRow n j 0

def capBiasUnit : ℝ := Real.sqrt (2 / π)

/-- Conditional score for a standardized sum of d raw inputs. -/
def capScore (d : ℕ) (x : ℝ) :=
  capBiasUnit * Real.sqrt d * x -
    d * (2 * (1 - Q (x / Real.sqrt (d - 1 : ℝ))) - 1)

def centeredPair (t s : ℝ) := (s-2*t)/Real.sqrt 2

/-- Uses only the first total s and a single additional answer v. -/
def capContribution (t s v : ℝ) : ℝ :=
  if |s-4*t| ≤ 1 then
    capScore 4 ((s-4*t)/2) + capScore 2 (centeredPair t v)
  else
    capScore 2 (centeredPair t v) + capScore 2 (centeredPair t (s-v))

def capDecode (n : ℕ) (ε : ℝ) (a v : CapSlot → ℝ) : ℝ :=
  pilotOf n a + capBiasUnit * ε^2 *
    ∑ j, capContribution (pilotOf n a) (fourTotal a j) (v (.inr j))

theorem capScore_continuous (d : ℕ) : Continuous (capScore d) := by
  have qc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (dQ x).continuousAt
  unfold capScore
  fun_prop

theorem capContribution_meas {Ω : Type} [MeasurableSpace Ω] {t s v : Ω → ℝ}
    (ht : Measurable t) (hs : Measurable s) (hv : Measurable v) :
    Measurable (fun z => capContribution (t z) (s z) (v z)) := by
  have m (d : ℕ) := (capScore_continuous d).measurable
  unfold capContribution centeredPair
  apply Measurable.ite
  · exact measurableSet_le (continuous_abs.measurable.comp (hs.sub (measurable_const.mul ht))) measurable_const
  · apply Measurable.add
    · exact (m 4).comp ((hs.sub (measurable_const.mul ht)).div_const 2)
    · exact (m 2).comp ((hv.sub (measurable_const.mul ht)).div_const _)
  · apply Measurable.add
    · exact (m 2).comp ((hv.sub (measurable_const.mul ht)).div_const _)
    · exact (m 2).comp (((hs.sub hv).sub (measurable_const.mul ht)).div_const _)

theorem pilotOf_meas (n : ℕ) : Measurable (pilotOf n) :=
  (measurable_pi_apply _).div_const _

theorem capDecode_meas (n : ℕ) (ε : ℝ) :
    Measurable (fun z : (CapSlot → ℝ) × (CapSlot → ℝ) => capDecode n ε z.1 z.2) := by
  have mt : Measurable (fun z : (CapSlot → ℝ) × (CapSlot → ℝ) => pilotOf n z.1) :=
    (pilotOf_meas n).comp measurable_fst
  unfold capDecode
  apply Measurable.add mt
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  apply capContribution_meas mt
  · exact (measurable_pi_apply (Sum.inl (some j) : CapSlot)).comp measurable_fst
  · exact (measurable_pi_apply (Sum.inr j : CapSlot)).comp measurable_snd

theorem capNext_meas (n : ℕ) (j : CapSlot) (i : CapSite n) :
    Measurable (fun a => capNext n a j i) := by
  cases j with
  | inl j => exact measurable_const
  | inr j =>
    have h : MeasurableSet {a | centralGroup n a j} :=
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply (Sum.inl (some j) : CapSlot)).sub
        ((pilotOf_meas n).const_mul 4))) measurable_const
    simp only [capNext,ite_apply]
    exact Measurable.ite h measurable_const measurable_const

/-- Deterministic, but also well-defined in the presence of any independent seed. -/
def capProcedure (n : ℕ) (ε : ℝ) (S : Type) [MeasurableSpace S] :
    LinearPlan (CapSite n) CapSlot S where
  first := fun _ => capFirst n
  next := fun z => capNext n z.2
  decode := fun z => capDecode n ε z.2.1 z.2.2
  mfirst := fun _ _ => measurable_const
  mnext := fun j i => (capNext_meas n j i).comp measurable_snd
  mdecode := (capDecode_meas n ε).comp measurable_snd
  budget := by
    intro _ j
    cases j with
    | inl _ => exact Or.inr fun _ => rfl
    | inr _ => exact Or.inl rfl

variable {n : ℕ} {S : Type} [MeasurableSpace S]

/-- A matching can be chosen before seeing the data. -/
def WithinPairs {ι κ : Type} (mate : ι → ι) (a : κ → ι → ℝ) : Prop :=
  ∀ j i, a j (mate i) = a j i

theorem withinPairs_halfCap {ι κ : Type} [Fintype ι] [Fintype κ] {mate : ι → ι}
    (hm : ∀ i, mate i ≠ i) {a : κ → ι → ℝ} (h : WithinPairs mate a) :
    HalfCap a :=
  halfCap_of_matched fun i => ⟨mate i,hm i,fun j => (h j i).symm⟩

def groupMate (f : Fin n → Fin n) : CapSite n → CapSite n
  | .inl i => .inl (f i)
  | .inr (j,k,s) => .inr (j,k,!s)

theorem groupMate_free {f : Fin n → Fin n} (hf : ∀ i, f i ≠ i) :
    ∀ i, groupMate f i ≠ i := by
  rintro (i|⟨j,k,s⟩)
  · simpa [groupMate] using hf i
  · cases s <;> simp [groupMate]

theorem groupMate_involutive {f : Fin n → Fin n} (hf : Function.Involutive f) :
    Function.Involutive (groupMate f) := by
  rintro (i|⟨j,k,s⟩)
  · simp [groupMate,hf i]
  · simp [groupMate]

theorem capProcedure_pairs (f : Fin n → Fin n) (ε : ℝ) (z : S × (CapSite n → ℝ)) :
    WithinPairs (groupMate f) (realizedRows (capProcedure n ε S) z) := by
  intro j i
  have hp (k : Fin 8) (l : Fin 3) :
      capPairRow n k l (groupMate f i) = capPairRow n k l i := by
    rcases i with i|⟨r,s,b⟩ <;> rfl
  have ht : capPilotRow n (groupMate f i) = capPilotRow n i := by
    cases i <;> rfl
  rcases j with (_|j)|j <;>
    simp [realizedRows,nextRows,capProcedure,capFirst,capNext,ite_apply,hp,ht]

theorem capProcedure_allowed (hn : 2 ≤ n) (ε : ℝ) :
    AllowedPlan HalfCap true (capProcedure n ε S) := by
  constructor
  · intro z
    have h (i : Fin n) := Fintype.exists_ne_of_one_lt_card
      (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; exact hn) i
    exact withinPairs_halfCap (fun i => groupMate_free (fun l => (h l).choose_spec) i)
      (capProcedure_pairs (fun l => (h l).choose) ε z)
  · simp

end
end V8.RealModel
