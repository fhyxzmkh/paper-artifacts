import V8Math.FourthLp

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {g : X → ℝ}

theorem independent_square (hf : MemLp f 2 P) (hg : MemLp g 2 Q) (h0 : (∫ x, g x ∂Q) = 0) :
    (∫ z, (f z.1+g z.2)^2 ∂P.prod Q) = (∫ x, f x^2 ∂P) + ∫ y, g y^2 ∂Q := by
  have h1 : MemLp (fun z : Ω × X => f z.1) 2 (P.prod Q) :=
    hf.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun z : Ω × X => g z.2) 2 (P.prod Q) :=
    hg.comp_measurePreserving measurePreserving_snd
  rw [mean_sq_sum h1 h2,integral_prod_mul f g,h0,integral_fun_fst (fun x => f x^2),
    integral_fun_snd (fun y => g y^2),probReal_univ,probReal_univ]
  ring

theorem independent_fourth (hf : FourthLp f P) (hg : FourthLp g Q)
    (h0 : (∫ x, g x ∂Q) = 0) (h3 : (∫ x, g x^3 ∂Q) = 0) :
    (∫ z, (f z.1+g z.2)^4 ∂P.prod Q) = (∫ x, f x^4 ∂P) + (∫ y, g y^4 ∂Q) +
      6*(∫ x, f x^2 ∂P)*(∫ y, g y^2 ∂Q) := by
  have h1 := hf.comp (measurePreserving_fst (ν := Q))
  have h2 := hg.comp (measurePreserving_snd (μ := P))
  have e (z : Ω × X) : (f z.1+g z.2)^4 =
      f z.1^4 + g z.2^4 + 4*(f z.1^3*g z.2) + 4*(f z.1*g z.2^3) + 6*(f z.1^2*g z.2^2) := by
    ring
  simp_rw [e]
  rw [integral_five h1.int_four h2.int_four ((hf.int_cube.mul_prod hg.integrable).const_mul _)
    ((hf.integrable.mul_prod hg.int_cube).const_mul _)
    ((hf.second.integrable_sq.mul_prod hg.second.integrable_sq).const_mul _),
    integral_fun_fst (fun x => f x^4),integral_fun_snd (fun y => g y^4),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_prod_mul (fun x => f x^3) g,integral_prod_mul f (fun x => g x^3),
    integral_prod_mul (fun x => f x^2) (fun x => g x^2),h0,h3,probReal_univ,probReal_univ]
  ring

theorem fourth_jensen (hf : FourthLp f P) :
    (∫ x, f x ∂P)^4 ≤ ∫ x, f x^4 ∂P := by
  have h1 := integral_nonneg (μ := P) (f := fun x => (f x-(∫ y, f y ∂P))^2)
    (fun _ => sq_nonneg _)
  have h2 := integral_nonneg (μ := P) (f := fun x => (f x^2-(∫ y, f y^2 ∂P))^2)
    (fun _ => sq_nonneg _)
  rw [mean_sq_center hf.second] at h1
  rw [mean_sq_center hf.square] at h2
  simp_rw [← pow_mul,show (2:ℕ)*2=4 from rfl] at h2
  have h : (∫ x, f x ∂P)^2 ≤ ∫ x, f x^2 ∂P := by nlinarith only [h1]
  have hv := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith only [hv,h2]

theorem capScore_cube_mean (n : ℕ) : (∫ x, capScore n x^3 ∂standardG) = 0 := by
  apply integral_odd_standardG ((capScore_continuous n).measurable.pow_const (3:ℕ))
  intro x
  rw [capScore_odd]
  ring

end
end V8.RealModel
