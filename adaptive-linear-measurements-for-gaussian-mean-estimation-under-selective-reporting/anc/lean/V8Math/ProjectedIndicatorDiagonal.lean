import V8Math.ProjectedProduct

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section

/-- An integral under a unit-box vector with exactly m unit coefficients is the same integral
under the law of m individual reports. -/
theorem projected_indicator_diagonal_integral {I : Type} [Fintype I] {m : ℕ}
    {P : Measure ℝ} [IsProbabilityMeasure P] {q : I → ℝ}
    (hq : ∀ i, q i = 0 ∨ q i = 1) (hm : (∑ i, q i) = (m:ℝ))
    (f s : ℝ → ℝ) :
    (∫ x : I → ℝ, f (∑ i, q i*s (x i)) ∂repetitions I P) =
      ∫ x : Fin m → ℝ, f (∑ i, s (x i)) ∂repetitions (Fin m) P := by
  classical
  let A (i : I) := q i = 1
  let B := {i // A i}
  have hsum (g : I → ℝ) : (∑ i, q i*g i) = ∑ i : B, g i.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype A (fun i => q i*g i)]
    have h₁ : (∑ i : B, q i.1*g i.1) = ∑ i : B, g i.1 :=
      Finset.sum_congr rfl fun i _ => by rw [show q i.1 = 1 from i.2,one_mul]
    have h₀ (i : {i // ¬ A i}) : q i.1*g i.1 = 0 := by
      rw [(hq i.1).resolve_right i.2,zero_mul]
    simp only [h₀,Finset.sum_const_zero,add_zero]
    exact h₁
  have hqSum : (∑ i, q i) = (Fintype.card B:ℝ) := by
    simpa only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using (hsum fun _ => (1:ℝ))
  have hn : Fintype.card B = m := by exact_mod_cast hqSum.symm.trans hm
  let e : B ≃ Fin m := (Fintype.equivFin B).trans (finCongr hn)
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e
  have hT : MeasurePreserving T (repetitions B P) (repetitions (Fin m) P) :=
    measurePreserving_piCongrLeft (α := fun _ : Fin m => ℝ) (fun _ => P) e
  have hqT (x : B → ℝ) : (∑ i : Fin m, s (T x i)) = ∑ i : B, s (x i) := by
    exact (Fintype.sum_equiv e (fun i => s (x i)) (fun i => s (T x i))
      (fun i => by unfold T; rw [MeasurableEquiv.piCongrLeft_apply_apply])).symm
  calc
    _ = ∫ x : I → ℝ, f (∑ i : B, s (x i.1)) ∂repetitions I P := by simp_rw [hsum]
    _ = ∫ x : B → ℝ, f (∑ i : B, s (x i)) ∂repetitions B P := by
      simpa only [mul_one,integral_const,probReal_univ,one_smul] using
        (projected_block_mul_integral (P := P) A (fun x => f (∑ i : B, s (x i))) (fun _ => 1))
    _ = ∫ x : B → ℝ, f (∑ i : Fin m, s (T x i)) ∂repetitions B P := by simp_rw [hqT]
    _ = _ := hT.integral_comp' (fun x => f (∑ i : Fin m, s (x i)))

end
end V8.RealModel

