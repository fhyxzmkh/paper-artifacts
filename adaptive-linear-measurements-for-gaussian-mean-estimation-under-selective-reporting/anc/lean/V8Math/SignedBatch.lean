import V8Math.BatchTwo
import V8Math.CapPrefix
import V8Math.CapRename
import V8Math.SignedLower
import V8Math.SignedProtocol

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

variable {N m : ℕ}

def cappedBatchMinimax (N m r : ℕ) (ε : ℝ) :=
  sInf (strategyRisks (N := N) (m := m)
    (fun q => q.Fits r ∧ ∀ w, HalfCap (q.policy.realized w)) ε)

theorem QueryStrategy.calendar_realized (q : QueryStrategy N m) (c : BatchCalendar q.policy 2)
    (w : q.seed.space × (Fin N → ℝ)) :
    realizedRows (q.calendarPlan c) w = q.policy.realized w := by
  funext i j
  have hr := congrFun (q.calendar_rows c w) i
  change ((if i.val < q.firstCount c w.1 then q.policy.rows (w.1,0) i else 0) : Fin N → ℝ) j +
     ((if i.val < q.firstCount c w.1 then 0 else
       q.policy.rows (w.1,pilotAnswers (q.calendarPlan c) w) i) : Fin N → ℝ) j = _
  by_cases hi : i.val < q.firstCount c w.1
  · have hh := c.before 0 w.1 (q.policy.record w) 0 (by intro l hl; rw [c.start] at hl; omega)
    have hs : i.val < c.count 1 (w.1,q.policy.record w) := (q.firstCount_eq c _ _) ▸ hi
    simp only [ite_eq_left hi,Pi.zero_apply,add_zero]
    exact congrFun (hh.2 i hs) j
  · simp only [ite_eq_right hi,Pi.zero_apply,zero_add,hr]

theorem packedStrategy_halfCap (seed : QuerySeed) {d : LinearPlan (Fin N) (Fin m) seed.space}
    (hd : AllowedPlan HalfCap true d) (w : seed.space × (Fin N → ℝ)) :
    HalfCap ((packedStrategy seed d).policy.realized w) := by
  let u := slotPerm (d.mask w.1)
  have hrow (i : Fin m) : d.packed.realized w (u i) = realizedRows d w i := by
    unfold LinearPolicy.realized
    rw [show (d.packed.rows (w.1,d.packed.record w)) (u i) =
      if d.mask w.1 i = true then d.first w.1 i else nextRows d w i by
        unfold u
        rw [d.packed_coordinate,d.packed_pilot]
        rfl]
    funext j
    by_cases h : d.mask w.1 i = true
    · simp only [ite_eq_left h,realizedRows,nextRows,d.mask_next h,Pi.zero_apply,add_zero]
    · simp only [ite_eq_right h,realizedRows,d.mask_first h,Pi.zero_apply,zero_add]
  have he : d.packed.realized w = fun i => realizedRows d w (u.symm i) := by
    funext i
    simpa only [Equiv.apply_symm_apply] using hrow (u.symm i)
  change HalfCap (d.packed.realized w)
  rw [he]
  exact (hd.1 w).reindex _

theorem capped_batch_two (N m : ℕ) (ε : ℝ) :
    cappedBatchMinimax N m 2 ε = linearMinimax (HalfCap (ι := Fin N) (κ := Fin m)) true ε := by
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨q,⟨⟨c⟩,hcap⟩,rfl⟩
    refine ⟨q.seed,q.calendarPlan c,⟨?_,by simp⟩,?_⟩
    · intro w
      rw [q.calendar_realized c]
      exact hcap w
    · simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
        planLosses,q.calendar_output c]
  · rintro ⟨seed,d,hd,rfl⟩
    exact ⟨packedStrategy seed d,⟨packedStrategy_fits seed d,packedStrategy_halfCap seed hd⟩,
      (packedStrategy_risk seed d ε).symm⟩

theorem capped_batch_fixed (N m : ℕ) (ε : ℝ) :
    cappedBatchMinimax N m 1 ε = linearMinimax (HalfCap (ι := Fin N) (κ := Fin m)) false ε := by
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨q,⟨hq,hcap⟩,rfl⟩
    have hc : AllowedPlan HalfCap false (constantPlan q) := by
      refine ⟨fun w => ?_,fun _ _ _ => rfl⟩
      have he : realizedRows (constantPlan q) w = q.policy.realized (w.1,0) := by
        funext i j
        simp [realizedRows,nextRows,constantPlan]
      rw [he]
      exact hcap (w.1,0)
    refine ⟨q.seed,constantPlan q,hc,?_⟩
    simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
      planLosses,constantPlan_output q hq]
  · rintro ⟨seed,d,hd,rfl⟩
    have hd' : AllowedPlan noConstraint false d := ⟨fun _ => trivial,hd.2⟩
    refine ⟨constantStrategy seed d,⟨constantStrategy_fits seed d,?_⟩,?_⟩
    · intro w
      change HalfCap (d.first w.1)
      have hrow : realizedRows d w = d.first w.1 := by
        funext j i
        simp [realizedRows,nextRows,hd.2 rfl]
      exact hrow ▸ hd.1 w
    · simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
        planLosses,constantStrategy_output seed d hd']
      rfl

theorem signed_capped_batch_fixed_strict {N l : ℕ} {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015)
    (hl : 0 < l) (hu : 0.03045*((l:ℝ)*t^2) ≤ 0.06) :
    capSquare t * signedFixedFactor (l*t^2) < cappedBatchMinimax N l 1 t := by
  rw [capped_batch_fixed]
  exact signed_cap_fixed_strict ht he hl hu

theorem signed_adaptive_batch_upper {n k : ℕ} (hn : 2 ≤ n) (y ε : ℝ) :
    cappedBatchMinimax (n+4*k) (k+2) 2 ε ≤ sSup (planLosses noSeed (signedAdaptivePlan n k y) ε) := by
  let e : Fin (n+4*k) ≃ SignedSite n k := Fintype.equivOfCardEq (by simp only [Fintype.card_fin,signed_card_site])
  let u : Fin (k+2) ≃ SignedSlot k := Fintype.equivOfCardEq (by simp only [Fintype.card_fin,signed_card_slot])
  have h := rename_allowed e u (fun _ => rename_half e u) (signed_adaptive_allowed hn y)
  rw [capped_batch_two,← rename_losses e u]
  exact linearMinimax_le_plan h ε

end
end V8.RealModel


