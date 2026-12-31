import V8Math.SteinBranch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X J : Type} [MeasurableSpace X] [Fintype J]

theorem vector_integral_cs {P : Measure X} {f g : J → X → ℝ}
    (hf : ∀ j, MemLp (f j) 2 P) (hg : ∀ j, MemLp (g j) 2 P) :
    |∑ j, ∫ x, f j x*g j x ∂P| ≤
    √((∑ j, ∫ x, f j x^2 ∂P)*(∑ j, ∫ x, g j x^2 ∂P)) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => integral_cauchy (hf j) (hg j)).trans
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => √(∫ x, f j x^2 ∂P)) (fun j => √(∫ x, g j x^2 ∂P))
  have he (u : X → ℝ) : √(∫ x, u x^2 ∂P)^2 = ∫ x, u x^2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [he] at h
  exact h

theorem fair_second_bound {R : Bool → Measure X} [∀ b, IsProbabilityMeasure (R b)]
    {g : Bool × X → ℝ} (mg : Measurable g) (hg : UniformBound g) {y : ℝ}
    (h : ∀ b, (∫ x, g (b,x)^2 ∂R b) ≤ y) :
    (∫ x, g x^2 ∂fairLaw (R true) (R false)) ≤ y := by
  rw [fairLaw_mean (mg.pow_const 2) (hg.sq.integrable (mg.pow_const 2))]
  linarith only [h true,h false]

variable {I : Type} [Fintype I] {d : ℝ} {B : J → Option I → ℝ}

theorem mill_gradient_total (hd : 0 < d) (ho : OrthoRows B) {b : (J → ℝ) → ℝ}
    (h : ConditionalView (steinRead B) ((millDuo I).law d) fairSign b) (hb : UniformBound b)
    {G : J → (J → ℝ) → ℝ} (hG : PosteriorGradient (millDuo I) d B b G) :
    (∑ j, ∫ x, G j (steinRead B x)^2 ∂(millDuo I).law d) ≤ Fintype.card J*millF d := by
  have he (j : J) : rowRead (B j) (B j) = 1 := by simpa [rowRead] using ho j j
  have hj (j : J) : (∫ x, G j (steinRead B x)^2 ∂(millDuo I).law d) ≤ millF d := by
    apply (hG.energy hd h hb j).trans
    exact fair_second_bound (R := fun s => ((millDuo I).branch s).law d)
      ((millDuo I).rate_meas d (B j)) ((millDuo I).rate_bound hd _) (mill_branch_energy hd (he j))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)

end
end V8.RealModel
