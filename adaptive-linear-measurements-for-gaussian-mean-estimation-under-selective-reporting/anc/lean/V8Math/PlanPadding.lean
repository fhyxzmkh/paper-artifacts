import V8Math.MillMonotone
import V8Math.PlanTransport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K S : Type} [MeasurableSpace S]

def discardLast (x : Option K → ℝ) (i : K) := x (some i)

theorem discardLast_meas (K : Type) : Measurable (discardLast (K := K)) :=
  Measurable.of_eval fun i => measurable_pi_apply (some i)

def padPlan (d : LinearPlan I K S) : LinearPlan I (Option K) S where
  first s j := j.elim 0 (d.first s)
  next z j := j.elim 0 (d.next (z.1,discardLast z.2))
  decode z := d.decode (z.1,discardLast z.2.1,discardLast z.2.2)
  mfirst j i := by
    cases j with
    | none => exact measurable_const
    | some k => exact d.mfirst k i
  mnext j i := by
    cases j with
    | none => exact measurable_const
    | some k =>
      exact (d.mnext k i).comp (measurable_fst.prodMk ((discardLast_meas K).comp measurable_snd))
  mdecode := d.mdecode.comp (measurable_fst.prodMk
    (((discardLast_meas K).comp measurable_snd.fst).prodMk
      ((discardLast_meas K).comp measurable_snd.snd)))
  budget := by
    intro s j
    cases j with
    | none => exact Or.inl rfl
    | some k =>
      rcases d.budget s k with h|h
      · exact Or.inl h
      exact Or.inr fun a => h (discardLast a)

variable [Fintype I]

theorem padPlan_output (d : LinearPlan I K S) : planOutput (padPlan d) = planOutput d := rfl

theorem padPlan_allowed {d : LinearPlan I K S} {b : Bool} (hd : AllowedPlan noConstraint b d) :
    AllowedPlan noConstraint b (padPlan d) := by
  refine ⟨fun _ => trivial,?_⟩
  intro h s a
  funext j
  cases j with
  | none => rfl
  | some k => exact congrFun (hd.2 h s (discardLast a)) k

theorem plan_more (N m : ℕ) (b : Bool) (ε : ℝ) :
    linearMinimax (noConstraint (I := Fin N) (K := Fin (m+1))) b ε ≤
    linearMinimax (noConstraint (I := Fin N) (K := Fin m)) b ε := by
  let u : Fin (m+1) ≃ Option (Fin m) := Fintype.equivOfCardEq (by simp)
  rw [rename_minimax (C := noConstraint) (D := noConstraint)
    (Equiv.refl (Fin N)) u (fun _ => Iff.rfl)]
  apply le_csInf (planRisks_nonempty (by trivial) b ε)
  rintro _ ⟨seed,d,hd,rfl⟩
  exact linearMinimax_le_plan (seed := seed) (padPlan_allowed hd) ε

theorem fixed_more (N m : ℕ) (ε : ℝ) :
    fixedMinimax N (m+1) ε ≤ fixedMinimax N m ε := plan_more N m false ε

theorem two_more (N m : ℕ) (ε : ℝ) :
    twoBatchMinimax N (m+1) ε ≤ twoBatchMinimax N m ε := plan_more N m true ε

end
end V8.RealModel
