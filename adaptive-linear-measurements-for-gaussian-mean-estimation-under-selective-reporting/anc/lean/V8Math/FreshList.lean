import V8Math.Regroup
import V8Math.IndependentSum

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {m : ℕ}

abbrev listLaw (I : Type) [Fintype I] (P : Measure ℝ) := Measure.pi (fun _ : I => P)

theorem sublist_law (P : Measure ℝ) [IsProbabilityMeasure P] (e : Fin m ↪ I) :
    MeasurePreserving (fun x : I → ℝ => fun k => x (e k)) (listLaw I P) (copies P m) := by
  have hm : Measurable (fun x : I → ℝ => fun k => x (e k)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hi : iIndepFun (fun i (x : I → ℝ) => x i) (listLaw I P) :=
    iIndepFun_pi (μ := fun _ : I => P) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hx := iIndepFun.precomp e.injective hi
  refine ⟨hm,?_⟩
  have he := (iIndepFun_iff_map_fun_eq_pi_map (f := fun k (x : I → ℝ) => x (e k))
    (fun _ => (measurable_pi_apply _).aemeasurable)).mp hx
  rw [he]
  exact congrArg Measure.pi (funext fun _ => (measurePreserving_eval _ _).map_eq)

variable [DecidableEq I]

def freshAt (k : I) (p : ℝ × (I → ℝ)) (i : I) := if i=k then p.1 else p.2 i

omit [Fintype I] in
theorem freshAt_meas (k : I) : Measurable (freshAt k) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i=k
  · simp only [freshAt,h,ite_true];exact measurable_fst
  · simp only [freshAt,ite_eq_right h];exact (measurable_pi_apply _).comp measurable_snd

theorem freshAt_law (P : Measure ℝ) [IsProbabilityMeasure P] (k : I) :
    MeasurePreserving (freshAt k) (P.prod (listLaw I P)) (listLaw I P) := by
  refine ⟨freshAt_meas _,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let t := fun i => if i=k then (univ : Set ℝ) else s i
  have he : freshAt k ⁻¹' pi univ s = (s k) ×ˢ (pi univ t) := by
    ext p
    simp only [mem_preimage,mem_prod,Set.mem_pi,mem_univ,forall_true_left]
    constructor
    · intro h
      refine ⟨by simpa only [freshAt,ite_true] using h k,?_⟩
      intro i
      by_cases hi : i=k
      · simp [t,hi]
      · simpa only [t,freshAt,ite_eq_right hi] using h i
    · rintro ⟨ha,hb⟩ i
      by_cases hi : i=k
      · subst i;simpa only [freshAt,ite_true] using ha
      · simpa only [t,freshAt,ite_eq_right hi] using hb i
  rw [Measure.map_apply (freshAt_meas _) (MeasurableSet.univ_pi hs),he,Measure.prod_prod,
    listLaw,Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun i => P (s i)) (Finset.mem_univ k)]
  simp only [t,ite_true,measure_univ,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]

end
end V8.RealModel
