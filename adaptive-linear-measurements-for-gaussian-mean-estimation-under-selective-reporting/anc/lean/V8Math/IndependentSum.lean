import V8Math.PilotBase

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ}

abbrev copies (P : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

theorem copy_lp (hf : MemLp f 2 P) {n : ℕ} (i : Fin n) :
    MemLp (fun y => f (y i)) 2 (copies P n) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)

theorem copy_mean (P : Measure Ω) [IsProbabilityMeasure P] (mf : Measurable f)
    {n : ℕ} (i : Fin n) : (∫ y, f (y i) ∂copies P n) = ∫ x, f x ∂P := by
  have h := measurePreserving_eval (fun _ : Fin n => P) i
  have hi := integral_map h.aemeasurable mf.aestronglyMeasurable
  rw [h.map_eq] at hi
  exact hi.symm

theorem copy_pair (P : Measure Ω) [IsProbabilityMeasure P] (mf : Measurable f)
    {n : ℕ} (i j : Fin n) :
    (∫ y, f (y i)*f (y j) ∂copies P n) =
      (∫ x, f x ∂P)^2 + if i = j then (∫ x, f x^2 ∂P)-(∫ x, f x ∂P)^2 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true,← sq,add_sub_cancel]
    exact copy_mean P (mf.pow_const (2:ℕ)) i
  · have hind := iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => f)
      (fun _ => mf.aemeasurable)
    have h := (hind.indepFun hij).integral_mul_eq_mul_integral
      (mf.comp (measurable_pi_apply i)).aestronglyMeasurable
      (mf.comp (measurable_pi_apply j)).aestronglyMeasurable
    rw [ite_eq_right hij,add_zero,sq,← copy_mean P mf i]
    exact h.trans (by rw [copy_mean P mf i,copy_mean P mf j])

theorem copies_sum_lp (hf : MemLp f 2 P) (n : ℕ) :
    MemLp (fun y => ∑ i, f (y i)) 2 (copies P n) :=
  memLp_finsetSum _ (fun i _ => copy_lp hf i)

theorem copies_mean (mf : Measurable f) (hf : MemLp f 2 P) (n : ℕ) :
    (∫ y, ∑ i, f (y i) ∂copies P n) = n*(∫ x, f x ∂P) := by
  rw [integral_finsetSum _ (fun i _ => (copy_lp hf i).integrable (by norm_num))]
  simp [fun i : Fin n => copy_mean P mf i]

theorem copies_second (mf : Measurable f) (hf : MemLp f 2 P) (n : ℕ) :
    (∫ y, (∑ i, f (y i))^2 ∂copies P n) =
    n*(∫ x, f x^2 ∂P) + (n:ℝ)*(n-1:ℝ)*(∫ x, f x ∂P)^2 := by
  have hi (i j : Fin n) : Integrable (fun y => f (y i)*f (y j)) (copies P n) :=
    (copy_lp hf i).integrable_mul (copy_lp hf j)
  have he (y : Fin n → Ω) : (∑ i, f (y i))^2 = ∑ i, ∑ j, f (y i)*f (y j) := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  have hrow (i : Fin n) :
      (∫ y, ∑ j, f (y i)*f (y j) ∂copies P n) =
        ∑ j, ∫ y, f (y i)*f (y j) ∂copies P n :=
    integral_finsetSum _ (fun j _ => hi i j)
  simp_rw [hrow,copy_pair P mf]
  simp [Finset.sum_add_distrib]
  ring

end
end V8.RealModel
