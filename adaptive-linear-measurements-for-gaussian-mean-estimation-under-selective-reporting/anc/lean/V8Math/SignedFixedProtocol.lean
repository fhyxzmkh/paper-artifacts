import V8Math.SignedDesign
import V8Math.SignedOutput
import V8Math.SignedBatch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

abbrev SignedFixedSlot (k : ℕ) := Option (Fin k × Bool)

def signedPairSumRow (n k : ℕ) (j : Fin k) (b : Bool) : SignedSite n k → ℝ
  | .inl _ => 0
  | .inr (g,i) => if g=j ∧ decide (i.val < 2)=b then 1 else 0

def signedFixedRows (n k : ℕ) (s : SignedFixedSlot k) : SignedSite n k → ℝ :=
  s.elim (signedPilotRow n k) (fun ⟨j,b⟩ => signedPairSumRow n k j b)

def signedFixedDecode {k : ℕ} (n : ℕ) (a : SignedFixedSlot k → ℝ) :=
  let ν := a none/√(n:ℝ)
  ν+(capBiasUnit*1.25/k)*(∑ j, signedWeight 4 0.25 ((a (some (j,true))-a (some (j,false)))/2) *
    ((a (some (j,true))+a (some (j,false)))/2-2*ν))

def signedFixedPlan (n k : ℕ) : LinearPlan (SignedSite n k) (SignedFixedSlot k) noSeed.space where
  first _ := signedFixedRows n k
  next _ _ _ := 0
  decode z := signedFixedDecode n z.2.1
  mfirst _ _ := measurable_const
  mnext _ _ := measurable_const
  mdecode := by unfold signedFixedDecode signedWeight; fun_prop
  budget _ _ := Or.inr fun _ => rfl

theorem signed_fixed_prepare_cap {n k : ℕ} (hn : 2 ≤ n) : HalfCap (signedFixedRows n k) := by
  apply halfCap_of_matched
  intro i
  cases i with
  | inl i =>
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
      (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; omega) i
    refine ⟨.inl j,by simp [hj],fun s => ?_⟩
    cases s <;> rfl
  | inr gi =>
    obtain ⟨g,i⟩ := gi
    obtain ⟨j,hj,hc⟩ : ∃ j : Fin 4, j ≠ i ∧ decide (j.val < 2)=decide (i.val < 2) := by
      fin_cases i
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
    refine ⟨.inr (g,j),by simp [hj],fun s => ?_⟩
    cases s with
    | none => rfl
    | some s =>
      obtain ⟨r,b⟩ := s
      simp only [signedFixedRows,Option.elim_some,signedPairSumRow,hc]

theorem signed_fixed_allowed {n k : ℕ} (hn : 2 ≤ n) :
    AllowedPlan HalfCap false (signedFixedPlan n k) := by
  refine ⟨fun z => ?_,fun _ _ _ => rfl⟩
  have hrow : realizedRows (signedFixedPlan n k) z = signedFixedRows n k := by
    funext j i
    simp [realizedRows,nextRows,signedFixedPlan]
  rw [hrow]
  exact signed_fixed_prepare_cap hn

theorem signed_fixed_card_slot (k : ℕ) : Fintype.card (SignedFixedSlot k) = 2*k+1 := by
  simp [SignedFixedSlot,Fintype.card_prod,Nat.mul_comm]

def signedIdealWith {n k : ℕ} (a v : Fin 4 → ℝ) (d p y : ℝ) (x : SignedSite n k → ℝ) :=
  signedSamplePilot x +
    (capBiasUnit*y/k)*(∑ j, signedWeight d p (rowRead a (fun i => x (.inr (j,i)))) *
      (rowRead v (fun i => x (.inr (j,i)))-√d*signedSamplePilot x))

theorem signed_ideal_with_adaptive {n k : ℕ} (y : ℝ) (x : SignedSite n k → ℝ) :
    signedIdealWith signedContrast4 signedTotal2 2 0.497 y x = signedIdeal y x := rfl

theorem signed_fixed_read_pair {n k : ℕ} (z : noSeed.space × (SignedSite n k → ℝ))
    (j : Fin k) (b : Bool) :
    pilotAnswers (signedFixedPlan n k) z (some (j,b)) =
      ∑ i : Fin 4, (if decide (i.val < 2)=b then 1 else 0)*z.2 (.inr (j,i)) := by
  change rowRead (signedPairSumRow n k j b) z.2 = _
  rw [rowRead,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [signedPairSumRow,zero_mul,Finset.sum_const_zero,zero_add]
  have h (g : Fin k) :
      (∑ i : Fin 4, (if g=j ∧ decide (i.val < 2)=b then (1:ℝ) else 0)*z.2 (.inr (g,i))) =
        if g=j then (∑ i : Fin 4, (if decide (i.val < 2)=b then 1 else 0)*z.2 (.inr (j,i))) else 0 := by
    by_cases hg : g=j
    · subst g
      simp
    · simp [hg]
  simp_rw [h]
  simp

theorem signed_fixed_output {n k : ℕ} (hn : 0 < n) (z : noSeed.space × (SignedSite n k → ℝ)) :
    planOutput (signedFixedPlan n k) z =
      clipLocation (signedIdealWith signedFixedContrast4 signedTotal4 4 0.25 1.25 z.2) := by
  let a := pilotAnswers (signedFixedPlan n k) z
  have hν : a none/√(n:ℝ) = signedSamplePilot z.2 := by
    change (rowRead (signedPilotRow n k) z.2)/√(n:ℝ) = _
    exact signed_pilot_read (y := 1.25) hn z
  have hD (j : Fin k) :
      (a (some (j,true))-a (some (j,false)))/2 =
        rowRead signedFixedContrast4 (fun i => z.2 (.inr (j,i))) := by
    change (pilotAnswers (signedFixedPlan n k) z (some (j,true))-
      pilotAnswers (signedFixedPlan n k) z (some (j,false)))/2 = _
    rw [signed_fixed_read_pair,signed_fixed_read_pair]
    norm_num [rowRead,signedFixedContrast4,Fin.sum_univ_succ]
    ring
  have hU (j : Fin k) :
      (a (some (j,true))+a (some (j,false)))/2 =
        rowRead signedTotal4 (fun i => z.2 (.inr (j,i))) := by
    change (pilotAnswers (signedFixedPlan n k) z (some (j,true))+
      pilotAnswers (signedFixedPlan n k) z (some (j,false)))/2 = _
    rw [signed_fixed_read_pair,signed_fixed_read_pair]
    norm_num [rowRead,signedTotal4,Fin.sum_univ_succ]
    ring
  change clipLocation (signedFixedDecode n a) = _
  congr 1
  unfold signedFixedDecode signedIdealWith
  simp_rw [hν,hD,hU,show √(4:ℝ) = 2 by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]

theorem signed_fixed_batch_upper {n k : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    cappedBatchMinimax (n+4*k) (2*k+1) 1 ε ≤ sSup (planLosses noSeed (signedFixedPlan n k) ε) := by
  let e : Fin (n+4*k) ≃ SignedSite n k := Fintype.equivOfCardEq (by simp only [Fintype.card_fin,signed_card_site])
  let u : Fin (2*k+1) ≃ SignedFixedSlot k := Fintype.equivOfCardEq (by simp only [Fintype.card_fin,signed_fixed_card_slot])
  have h := rename_allowed e u (fun _ => rename_half e u) (signed_fixed_allowed hn (k := k))
  rw [capped_batch_fixed,← rename_losses e u]
  exact linearMinimax_le_plan h ε

end
end V8.RealModel
