import V8Math.CopiesFourth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {g : X → ℝ}

theorem affine_pair_square (hf : MemLp f 2 P) (hg : MemLp g 2 Q) (a e : ℝ) :
    (∫ z, (a+e*(f z.1+g z.2))^2 ∂P.prod Q) =
      (a+e*((∫ x, f x ∂P)+(∫ y, g y ∂Q)))^2+
      e^2*((∫ x, f x^2 ∂P)-(∫ x, f x ∂P)^2+(∫ y, g y^2 ∂Q)-(∫ y, g y ∂Q)^2) := by
  have hi : MemLp (fun p : Ω × X => f p.1) 2 (P.prod Q) :=
    hf.comp_measurePreserving measurePreserving_fst
  have hj : MemLp (fun p : Ω × X => g p.2) 2 (P.prod Q) :=
    hg.comp_measurePreserving measurePreserving_snd
  have h : MemLp (fun p : Ω × X => e*(f p.1+g p.2)) 2 (P.prod Q) := (hi.add hj).const_mul _
  have he (z : Ω × X) : a+e*(f z.1+g z.2) = e*(f z.1+g z.2)- -a := by ring
  simp_rw [he]
  rw [mean_sq_center h]
  simp_rw [mul_pow]
  rw [integral_const_mul,integral_const_mul,mean_sq_sum hi hj,integral_add
      (hi.integrable (by norm_num)) (hj.integrable (by norm_num)),integral_prod_mul f g,
    integral_fun_fst f,integral_fun_snd g,integral_fun_fst (fun x => f x^2),
    integral_fun_snd (fun y => g y^2),probReal_univ,probReal_univ]
  ring

theorem copies_joint_square (mf : Measurable f) (hf : MemLp f 2 P)
    (mg : Measurable g) (hg : MemLp g 2 Q) (a e : ℝ) (k j : ℕ) :
    (∫ z, (a+e*((∑ i, f (z.1 i))+(∑ i, g (z.2 i))))^2 ∂(copies P k).prod (copies Q j)) =
      (a+(k*e*(∫ x, f x ∂P)+j*e*(∫ y, g y ∂Q)))^2+
      (k*e^2*((∫ x, f x^2 ∂P)-(∫ x, f x ∂P)^2)+j*e^2*((∫ y, g y^2 ∂Q)-(∫ y, g y ∂Q)^2)) := by
  rw [affine_pair_square (copies_sum_lp hf k) (copies_sum_lp hg j),
    copies_mean mf hf,copies_mean mg hg,copies_second mf hf,copies_second mg hg]
  ring

end
end V8.RealModel
