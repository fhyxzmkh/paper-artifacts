import V8Math.ColumnTest

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ} {f : ℝ → ℂ}

def capBLProduct (B : κ → Option ι → ℝ) (f : ℝ → ℂ) :=
  ∏ i : ι with 0 < leverage B (some i),
    capPhi f (1/leverage B (some i)) ^ leverage B (some i)

theorem columnTest_product (B : κ → Option ι → ℝ) (hm : (∫ x, f x ∂standardG) = 0)
    (z : κ → ℂ) : frameIntegrandC B (columnTest B f) z =
      ∏ i, ‖capEntire f (complexColumn B z (some i))‖ ^ 2 := by
  rw [frameIntegrandC,Fintype.prod_option]
  have h : columnTest B f none (complexColumn B z none) = 1 := rfl
  rw [h,Real.one_rpow,one_mul]
  exact Finset.prod_congr rfl fun i _ => columnTest_power B hm z i

theorem columnTest_majorant (B : κ → Option ι → ℝ) (f : ℝ → ℂ) :
    frameMajorantC B (columnTest B f) = capBLProduct B f := by
  rw [frameMajorantC,Fintype.prod_option,capBLProduct,Finset.prod_filter]
  have he : (∫ z, columnTest B f none ((√(leverage B none):ℂ)*z) ∂complexG) = 1 := by
    simp [columnTest]
  rw [he,Real.one_rpow,one_mul]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hp : 0 < leverage B (some i)
  · rw [ite_eq_left hp,columnTest,leverageTest_mean f hp]
  · have hz := le_antisymm (not_lt.mp hp) (leverage_nonneg B (some i))
    rw [ite_eq_right hp,hz,Real.rpow_zero]

theorem cap_one_lp (hf : MemLp f 2 standardG) :
    MemLp (fun y => 1+f y) 2 standardG := (memLp_const (1:ℂ)).add hf

/-- The equality and the product inequality in (capBL). The auxiliary Gaussian
    column is retained in the frame with a constant test function. -/
theorem cap_BL (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (hf : MemLp f 2 standardG) (hm : (∫ x, f x ∂standardG) = 0) :
    (∫ z, ‖projectedProduct ho (cap_one_lp hf) z‖^2 ∂gaussianRows κ) =
      (∫ z, ∏ i, ‖1+scalarTransform f (complexColumn B z (some i))‖^2 ∂complexRows κ) ∧
    (∫ z, ∏ i, ‖1+scalarTransform f (complexColumn B z (some i))‖^2 ∂complexRows κ) ≤
      capBLProduct B f := by
  constructor
  · rw [cap_fock_identity]
    simp_rw [scalarTransform_add_one hf]
  · have h := (complex_frame_bound ho (columnTest_cont B hf) (columnTest_nonneg B f)
      (columnTest_int hl hf hm)).2
    simp_rw [columnTest_product B hm,columnTest_majorant] at h
    exact h

theorem cap_BL_uniform (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (hf : MemLp f 2 standardG) (hm : (∫ x, f x ∂standardG) = 0) {A : ℝ}
    (ha : 0 < A) (hu : ∀ q : ℝ, 2 ≤ q → capPhi f q ≤ A) :
    (∫ z, ‖projectedProduct ho (cap_one_lp hf) z‖^2 ∂gaussianRows κ) ≤ A ^ reportTrace B := by
  obtain ⟨h1,h2⟩ := cap_BL ho hl hf hm
  rw [h1]
  refine h2.trans ?_
  have ht : (∑ i : ι with 0 < leverage B (some i), leverage B (some i)) = reportTrace B :=
    Finset.sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (leverage_nonneg B _) (Ne.symm hi))
  rw [← ht,Real.rpow_sum_of_pos ha,capBLProduct]
  apply Finset.prod_le_prod₀
  · intro i hi
    have hq := leverage_inverse (Finset.mem_filter.mp hi).2 (hl i)
    exact Real.rpow_nonneg (zero_le_one.trans (capPhi_ge_one hq hf hm)) _
  intro i hi
  have hq := leverage_inverse (Finset.mem_filter.mp hi).2 (hl i)
  exact Real.rpow_le_rpow (zero_le_one.trans (capPhi_ge_one hq hf hm))
    (hu _ hq) (leverage_nonneg _ _)

end
end V8.RealModel
