import V8Math.ProjectedProduct

open Real MeasureTheory Set
open scoped Real Classical
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section


theorem projected_weighted_pair_sum {I : Type} [Fintype I] [DecidableEq I]
    (p w : I → ℝ) {i j : I} (hij : i ≠ j) :
    (∑ k, p k*w k) = p i*w i+p j*w j+(∑ k : {k : I // ¬(k=i ∨ k=j)}, p k.1*w k.1) := by
  let S (k : I) := k=i ∨ k=j
  let A := {k // S k}
  let i₀ : A := ⟨i,Or.inl rfl⟩
  let j₀ : A := ⟨j,Or.inr rfl⟩
  have hneq : i₀ ≠ j₀ := fun h => hij (congrArg Subtype.val h)
  have hU : (Finset.univ : Finset A) = {i₀,j₀} := by
    ext k
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    rcases k.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rw [← Fintype.sum_subtype_add_sum_subtype S (fun k => p k*w k)]
  have he : (∑ k : A, p k.1*w k.1) = p i*w i+p j*w j := by
    rw [hU,Finset.sum_pair hneq]
  rw [he]


variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem projected_weighted_prod_first {W C : A → ℝ} {R : B → ℝ}
    (hW : Integrable W μ) (hWC : Integrable (fun x => W x*C x) μ)
    (hR : Integrable R ν) (hR₀ : (∫ y, R y ∂ν) = 0) :
    (∫ u : A × B, (C u.1+R u.2)*W u.1 ∂μ.prod ν) = ∫ x, W x*C x ∂μ := by
  have hA : Integrable (fun u : A × B => W u.1*C u.1) (μ.prod ν) := hWC.comp_fst ν
  have hB : Integrable (fun u : A × B => W u.1*R u.2) (μ.prod ν) := hW.mul_prod hR
  have hE (u : A × B) : (C u.1+R u.2)*W u.1 = W u.1*C u.1+W u.1*R u.2 := by ring
  have hInt : (∫ u : A × B, W u.1*C u.1 ∂μ.prod ν) = ∫ x, W x*C x ∂μ := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun x => W x*C x) (fun _ => 1))
  have hB' : (∫ u : A × B, W u.1*R u.2 ∂μ.prod ν) = 0 := by
    rw [integral_prod_mul W R,hR₀,mul_zero]
  simp_rw [hE]
  rw [integral_add hA hB,hB',add_zero,hInt]

theorem projected_weighted_prod_second {W C : A → ℝ} {R : B → ℝ}
    (hW : Integrable W μ) (hWC : Integrable (fun x => W x*C x) μ)
    (hWC₂ : Integrable (fun x => W x*C x^2) μ) (hR : MemLp R 2 ν)
    (hR₀ : (∫ y, R y ∂ν) = 0) :
    (∫ u : A × B, (C u.1+R u.2)^2*W u.1 ∂μ.prod ν) =
      (∫ x, W x*C x^2 ∂μ)+(∫ x, W x ∂μ)*(∫ y, R y^2 ∂ν) ∧
    Integrable (fun u : A × B => (C u.1+R u.2)^2*W u.1) (μ.prod ν) := by
  have hA : Integrable (fun u : A × B => W u.1*C u.1^2) (μ.prod ν) := hWC₂.comp_fst ν
  have hRi : Integrable R ν := hR.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hM : Integrable (fun u : A × B => 2*(W u.1*C u.1*R u.2)) (μ.prod ν) :=
    (hWC.mul_prod hRi).const_mul 2
  have hB : Integrable (fun u : A × B => W u.1*R u.2^2) (μ.prod ν) :=
    hW.mul_prod hR.integrable_sq
  have hSum : Integrable (fun u : A × B => W u.1*C u.1^2+2*(W u.1*C u.1*R u.2)) (μ.prod ν) :=
    hA.add hM
  have he (u : A × B) : (C u.1+R u.2)^2*W u.1 =
      W u.1*C u.1^2+2*(W u.1*C u.1*R u.2)+W u.1*R u.2^2 := by ring
  have hZ : (∫ u : A × B, W u.1*C u.1*R u.2 ∂μ.prod ν) = 0 := by
    rw [integral_prod_mul (fun x => W x*C x) R,hR₀,mul_zero]
  have hFirst : (∫ u : A × B, W u.1*C u.1^2 ∂μ.prod ν) = ∫ x, W x*C x^2 ∂μ := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      (integral_prod_mul (μ := μ) (ν := ν) (fun x => W x*C x^2) (fun _ => 1))
  simp_rw [he]
  refine ⟨?_,hSum.add hB⟩
  rw [integral_add hSum hB,integral_add hA hM,integral_const_mul,hZ,mul_zero,add_zero,hFirst,
      integral_prod_mul W (fun y => R y^2)]

end
end V8.RealModel
