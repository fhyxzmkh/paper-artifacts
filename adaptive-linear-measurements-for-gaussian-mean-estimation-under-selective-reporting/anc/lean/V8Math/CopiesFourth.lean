import V8Math.IndependentSum
import V8Math.IndependentPowers
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {g : X → ℝ}

theorem centered_add_fourth (hf : FourthLp f P) (hg : FourthLp g Q)
    (h0 : (∫ x, g x ∂Q) = 0) (h1f : (∫ x, f x ∂P) = 0) :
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
    integral_prod_mul (fun x => f x^2) (fun x => g x^2),h0,h1f,probReal_univ,probReal_univ]
  ring


theorem copies_fourLp (hf : FourthLp f P) (n : ℕ) :
    FourthLp (fun y => ∑ i, f (y i)) (copies P n) := by
  have hs (s : Finset (Fin n)) : FourthLp (fun y => ∑ i ∈ s, f (y i)) (copies P n) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact FourthLp.const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf.comp (measurePreserving_eval (fun _ : Fin n => P) i)).add ih
  exact hs Finset.univ

theorem copies_fourth (mf : Measurable f) (hf : FourthLp f P)
    (hz : (∫ x, f x ∂P) = 0) (n : ℕ) :
    (∫ y, (∑ i, f (y i))^4 ∂copies P n) =
      n*(∫ x, f x^4 ∂P)+3*n*(n-1:ℝ)*(∫ x, f x^2 ∂P)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : MeasurePreserving (fun w : Fin (n+1) → Ω => (w 0,fun i : Fin n => w i.succ))
        (copies P (n+1)) (P.prod (copies P n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0
    have hm : Measurable (fun p : Ω × (Fin n → Ω) => (f p.1+∑ i, f (p.2 i))^4) := by fun_prop
    have h0 : (∫ y, ∑ i, f (y i) ∂copies P n) = 0 := by
      rw [copies_mean mf hf.second,hz,mul_zero]
    have he := preserved_integral hp hm
    simp only [Fin.sum_univ_succ]
    rw [← he,centered_add_fourth hf (copies_fourLp hf n) h0 hz,ih,
      copies_second mf hf.second,hz,Nat.cast_succ]
    ring

end
end V8.RealModel
