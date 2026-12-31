import V8Math.SearchHits
import V8Math.TreeShortage
import V8Math.TreeReplayAbortLaw
import V8Math.OrderFixedUpper

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel
noncomputable section
namespace Search

theorem upperCount_eq_hits {n : ℕ} (f : ℝ → ℝ) (v : ℝ) (y : Reports n) :
    Ranks.upperCount (fun i => f (y i)) v = hits (fun i (r : Reports n) => f (r i)) v y := by
  rw [Ranks.upperCount_eq]
  rfl

theorem count_shortage_meas {n : ℕ} {f : ℝ → ℝ} (mf : Measurable f) (v : ℝ) (k : ℕ) :
    MeasurableSet {y : Reports n | Ranks.upperCount (fun i => f (y i)) v < k} := by
  simp_rw [Ranks.upperCount_eq]
  apply measurableSet_lt _ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.ite (measurableSet_lt measurable_const (mf.comp (measurable_pi_apply i)))
      measurable_const

theorem count_shortage_copies {n k : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (mf : Measurable f) (v : ℝ)
    (hm : 2*(k:ℝ) ≤ n*P.real {x | v < f x}) :
    (copies P n).real {y : Reports n | Ranks.upperCount (fun i => f (y i)) v < k} ≤
      exp (-(k:ℝ)/10) := by
  let Y := fun i : Fin n => fun y : Reports n => f (y i)
  have mY (i : Fin n) : Measurable (Y i) := mf.comp (measurable_pi_apply i)
  have hI : iIndepFun Y (copies P n) :=
    iIndepFun_pi (μ:=fun _ : Fin n => P) (X:=fun _ => f) (fun _ => mf.aemeasurable)
  have hProb (i : Fin n) : prob (copies P n) Y v i = P.real {x | v < f x} := by
    exact list_hit_mass i (measurableSet_lt measurable_const mf)
  have hR : rate (copies P n) Y v = n*P.real {x | v < f x} := by
    simp [rate,hProb]
  simpa only [upperCount_eq_hits,Y] using hit_shortage_probability mY hI v (hR ▸ hm)

theorem both_shortages {n : ℕ} {μ ε t : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone n ε t) (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P) :
    (copies P n).real {y : Reports n |
      Ranks.upperCount y (treeBaseTail t) < ranks t ε ∨
      Ranks.upperCount (fun i => -y i) (treeBaseTail t) < ranks t ε} ≤
      2*exp (-(ranks t ε:ℝ)/10) := by
  let _ := hp.1
  have hC := baseline_hit_expectation z hμ hp
  have hL : {x : ℝ | treeBaseTail t < -x} = Iio (-treeBaseTail t) := by
    ext x
    change treeBaseTail t < -x ↔ x < -treeBaseTail t
    constructor <;> intro h <;> linarith
  have hR := count_shortage_copies (f:=id) measurable_id (treeBaseTail t) hC.1
  have hL' := count_shortage_copies (f:=fun x => -x) measurable_neg (treeBaseTail t) (hL ▸ hC.2)
  change (copies P n).real ({y : Reports n | Ranks.upperCount y (treeBaseTail t) < ranks t ε} ∪
      {y : Reports n | Ranks.upperCount (fun i => -y i) (treeBaseTail t) < ranks t ε}) ≤ _
  apply (measureReal_union_le _ _).trans
  exact (add_le_add hR hL').trans_eq (by ring)

end Search
end
end V8.RealModel
