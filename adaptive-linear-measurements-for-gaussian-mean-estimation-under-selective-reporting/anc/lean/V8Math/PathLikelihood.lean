import V8Math.PathDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I]

def pathTotal (s : ℝ → ℝ) (x : I → ℝ) := ∑ i, s (x i)

theorem pathTotal_meas {s : ℝ → ℝ} (ms : Measurable s) : Measurable (pathTotal (I := I) s) :=
  Finset.measurable_sum _ fun i _ => ms.comp (measurable_pi_apply i)

theorem path_total_slope (f : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (a : ℝ) (x : I → ℝ) :
    pathSlope (fun _ => f) (fun _ y => s y*f a y) a x =
      pathTotal s x * iidPDF I (f a) x := by
  rw [pathSlope,pathTotal,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iidPDF,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ring

variable {P : Measure ℝ} [IsProbabilityMeasure P] {p : ℝ → ℝ → ℝ}
  {a : ℝ} {s : ℝ → ℝ} {F : ℝ → (I → ℝ) → ℝ} {d : (I → ℝ) → ℝ}

theorem path_derivative (hp : ProjectedDensity id P volume (p a)) (ms : Measurable s)
    (hd : PathField a p (fun x => s x*p a x) volume) (ht : BoundedPath a F d) :
    HasDerivAt (fun b => ∫ x, F b x*iidPDF I (p b) x)
      (∫ x, d x+F a x*pathTotal s x ∂repetitions I P) a := by
  have hi := (ht.mul (path_product (fun _ : I => hd))).integral.2
  have hm : Measurable (fun x => d x+F a x*pathTotal s x) :=
    ht.slope.add ((ht.meas _).mul (pathTotal_meas ms))
  rw [iid_expect hp hm]
  have he (x : I → ℝ) : (d x+F a x*pathTotal s x)*iidPDF I (p a) x =
      d x*pathProduct (fun _ => p) a x+
      F a x*pathSlope (fun _ => p) (fun _ y => s y*p a y) a x := by
    rw [path_total_slope];unfold pathProduct iidPDF;ring
  simp_rw [he]
  exact hi

theorem path_derivative_on {Q : ℝ → Measure ℝ} {U : Set ℝ}
    (hm : ∀ b ∈ U, IsProbabilityMeasure (Q b))
    (hp : ∀ b ∈ U, ProjectedDensity id (Q b) volume (p b)) (ha : a ∈ U) (ms : Measurable s)
    (hd : PathField a p (fun x => s x*p a x) volume) (ht : BoundedPath a F d) :
    HasDerivWithinAt (fun b => ∫ x, F b x ∂repetitions I (Q b))
      (∫ x, d x+F a x*pathTotal s x ∂repetitions I (Q a)) U a := by
  let _ := hm a ha
  have he (b : ℝ) (hb : b ∈ U) :
      (∫ x, F b x ∂repetitions I (Q b)) = ∫ x, F b x*iidPDF I (p b) x := by
    let _ := hm b hb
    exact iid_expect (hp b hb) (ht.meas b)
  exact (path_derivative (hp a ha) ms hd ht).hasDerivWithinAt.congr he (he a ha)

end
end V8.RealModel
