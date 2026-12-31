import V8Math.SignExperiment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι] {q : Measure ℝ} [IsProbabilityMeasure q]

theorem sample_eval (q : Measure ℝ) [IsProbabilityMeasure q] (i : ι)
    {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ y, f (y i) ∂Measure.pi (fun _ : ι => q)) = ∫ u, f u ∂q := by
  have h := measurePreserving_eval (fun _ : ι => q) i
  have e := integral_map h.aemeasurable hm.aestronglyMeasurable
  rw [h.map_eq] at e
  exact e.symm

theorem rowRead_lp {p : ENNReal} (hq : MemLp (fun y => y) p q) (u : ι → ℝ) :
    MemLp (rowRead u) p (Measure.pi (fun _ : ι => q)) := by
  apply memLp_finsetSum
  intro i _
  exact (hq.comp_measurePreserving (measurePreserving_eval (fun _ : ι => q) i)).const_mul (u i)

theorem rowRead_expectation (hq : MemLp (fun y => y) 2 q) (u : ι → ℝ) :
    (∫ y, rowRead u y ∂Measure.pi (fun _ : ι => q)) = (∑ i, u i) * ∫ x, x ∂q := by
  have hi (i : ι) : Integrable (fun y => u i * y i) (Measure.pi (fun _ : ι => q)) :=
    ((hq.comp_measurePreserving (measurePreserving_eval (fun _ : ι => q) i)).const_mul (u i)).integrable
      (by norm_num)
  unfold rowRead
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, sample_eval q i (f := fun y => y) measurable_id]

theorem sample_cross [DecidableEq ι] (hz : (∫ y, y ∂q) = 0) (i j : ι) :
    (∫ y, y i * y j ∂Measure.pi (fun _ : ι => q)) =
      if i = j then ∫ y, y^2 ∂q else 0 := by
  by_cases he : i = j
  · subst j
    simp only [↓reduceIte,← sq]
    exact sample_eval q i (f := fun y => y^2) (by fun_prop)
  · have hind := iIndepFun_pi (μ := fun _ : ι => q) (X := fun _ y => y)
      (fun _ => measurable_id.aemeasurable)
    have h := (hind.indepFun he).integral_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    have e := sample_eval q i (f := fun y => y) measurable_id
    rw [ite_eq_right he]
    exact h.trans (by rw [e,hz,zero_mul])

theorem rowRead_second (hq : MemLp (fun y => y) 2 q) (hz : (∫ y, y ∂q) = 0) (u : ι → ℝ) :
    (∫ y, (rowRead u y)^2 ∂Measure.pi (fun _ : ι => q)) =
      (∑ i, u i^2) * ∫ y, y^2 ∂q := by
  classical
  let Q := Measure.pi (fun _ : ι => q)
  have hi (i : ι) : MemLp (fun y => y i) 2 Q :=
    hq.comp_measurePreserving (measurePreserving_eval (fun _ : ι => q) i)
  have hh (i j : ι) : Integrable (fun y => (u i * u j) * (y i * y j)) Q :=
    ((hi i).integrable_mul (hi j)).const_mul _
  have eq (y : ι → ℝ) : rowRead u y ^ 2 = ∑ i, ∑ j, (u i*u j)*(y i*y j) := by
    simp only [rowRead,sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hh i j),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  have hh' (j : ι) : (∫ y, (u i * u j) * (y i * y j) ∂Q) =
      (u i * u j) * (if i = j then ∫ y, y^2 ∂q else 0) := by
    rw [integral_const_mul]
    exact congrArg _ (sample_cross hz i j)
  simp_rw [hh']
  simp [sq]

theorem signSignal_lp {t : ℝ} (ht : |t| ≤ 1) :
    MemLp (fun y => y) 2 (signSignal t) := by
  let _ := signBase_prob ht
  have h : MeasurePreserving (fun y => y+t*capBiasUnit) (signBase t) (signSignal t) :=
    ⟨measurable_id.add_const _,rfl⟩
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  apply (integrable_map_measure (by fun_prop) h.aemeasurable).mpr
  exact ((signBase_memLp ht).add (memLp_const (t*capBiasUnit))).integrable_sq

end
end V8.RealModel
