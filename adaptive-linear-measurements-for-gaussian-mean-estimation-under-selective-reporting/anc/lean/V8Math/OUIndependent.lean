import V8Math.OUIdentity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

theorem independent_pair_integral {f : I → ℝ → ℝ} (hf : ∀ i, (∫ x, f i x ∂standardG) = 1)
    (g h : ℝ → ℝ) {i j : I} (hij : i ≠ j) :
    (∫ x, (∏ k, f k (x k))*g (x i)*h (x j) ∂gaussianRows I) =
    (∫ z, f i z*g z ∂standardG)*(∫ z, f j z*h z ∂standardG) := by
  classical
  let b := fun k z => f k z*(if k=i then g z else 1)*(if k=j then h z else 1)
  have he (x : I → ℝ) : (∏ k, f k (x k))*g (x i)*h (x j) = ∏ k, b k (x k) := by
    simp only [b,Finset.prod_mul_distrib]
    simp
  have hm (k : I) : (∫ z, b k z ∂standardG) =
      (if k=i then (∫ z, f i z*g z ∂standardG) else 1)*
      (if k=j then (∫ z, f j z*h z ∂standardG) else 1) := by
    by_cases hi : k=i
    · subst k;simp [b,hij]
    by_cases hj : k=j
    · subst k;simp [b,hij.symm]
    simp [b,hi,hj,hf]
  simp_rw [he]
  rw [gaussianRows,integral_fintype_prod_eq_prod b]
  simp only [hm,Finset.prod_mul_distrib]
  simp

theorem independent_scalar_integral {f : I → ℝ → ℝ} (hf : ∀ i, (∫ x, f i x ∂standardG) = 1)
    (g : ℝ → ℝ) (i : I) :
    (∫ x, (∏ k, f k (x k))*g (x i) ∂gaussianRows I) = ∫ z, f i z*g z ∂standardG := by
  classical
  let b := fun k z => f k z*(if k=i then g z else 1)
  have he (x : I → ℝ) : (∏ k, f k (x k))*g (x i) = ∏ k, b k (x k) := by
    simp only [b,Finset.prod_mul_distrib]
    simp
  have hm (k : I) : (∫ z, b k z ∂standardG) =
      if k=i then (∫ z, f i z*g z ∂standardG) else 1 := by
    by_cases hi : k=i
    · subst k;simp [b]
    simp [b,hi,hf]
  simp_rw [he]
  rw [gaussianRows,integral_fintype_prod_eq_prod b]
  simp [hm]

variable {u : I → HeatDatum}
    (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1)

include hu

omit [Fintype I] in
theorem ouMarginal_mass (t : ℝ) (i : I) : (∫ z, angleHeat 1 (u i).f t z ∂standardG) = 1 :=
  (angleHeat_integral (u i).fc.measurable ((u i).fb.integrable (u i).fc.measurable) t).trans (hu i)

theorem ouScore_pair (t : ℝ) (i j : I) (hij : i ≠ j) :
    (∫ x, ouValue u t x * (ouScore u t x i*ouScore u t x j) ∂gaussianRows I) =
    scalarMean (u i)*scalarMean (u j) := by
  simp_rw [ouValue_eq,ouScore_eq,← mul_assoc]
  rw [independent_pair_integral (ouMarginal_mass hu t)
    (heatD 1 (u i) t) (heatD 1 (u j) t) hij,scalarMean_eq,scalarMean_eq]

theorem ouScore_square (t : ℝ) (i : I) :
    (∫ x, ouValue u t x * (ouScore u t x i*ouScore u t x i) ∂gaussianRows I) =
    scalarInfo (u i) t := by
  simp_rw [ouValue_eq,ouScore_eq,← sq]
  exact independent_scalar_integral (ouMarginal_mass hu t) (fun z => heatD 1 (u i) t z^2) i

end
end V8.RealModel
