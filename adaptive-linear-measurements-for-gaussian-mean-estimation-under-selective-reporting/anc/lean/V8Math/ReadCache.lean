import V8Math.FreshList

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev ReadCache (I : Type) := I → Bool × ℝ

variable {I : Type}

def acceptValue (c : ReadCache I) (i : I) (z : ℝ) :=
  if (c i).1 then (c i).2 else z
def fillList (c : ReadCache I) (x : I → ℝ) (i : I) := acceptValue c i (x i)
def clearCache (I : Type) : ReadCache I := fun _ => (false,0)
def storeValue [DecidableEq I] (c : ReadCache I) (i : I) (z : ℝ) : ReadCache I :=
  fun j => if j=i then (true,z) else c j

theorem fillList_meas (c : ReadCache I) : Measurable (fillList c) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (MeasurableSet.const _) measurable_const (measurable_pi_apply i)

theorem fill_fresh [DecidableEq I] (c : ReadCache I) (i : I) (z : ℝ) (x : I → ℝ) :
    fillList c (freshAt i (z,x)) i = acceptValue c i z ∧
    fillList c (freshAt i (z,x)) = fillList (storeValue c i (acceptValue c i z)) x := by
  constructor
  · simp only [fillList,freshAt,ite_true]
  · funext j
    by_cases h : j=i
    · subst j
      simp [fillList,acceptValue,freshAt,storeValue]
    · simp [fillList,acceptValue,freshAt,storeValue,h]

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem listAt_meas {X : Type} [MeasurableSpace X] :
    Measurable (fun p : (I → X) × I => p.1 p.2) :=
  measurable_from_prod_countable_left fun i => measurable_pi_apply i

theorem acceptValue_meas :
    Measurable (fun p : ReadCache I × I × ℝ => acceptValue p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun p : ReadCache I × I × ℝ => p.1 p.2.1) :=
    listAt_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  exact Measurable.ite (measurableSet_eq_fun hm.fst measurable_const) hm.snd measurable_snd.snd

theorem storeValue_meas [DecidableEq I] :
    Measurable (fun p : ReadCache I × I × ℝ => storeValue p.1 p.2.1 p.2.2) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_snd.fst)
    (measurable_const.prodMk measurable_snd.snd) ((measurable_pi_apply j).comp measurable_fst)

end
end V8.RealModel
