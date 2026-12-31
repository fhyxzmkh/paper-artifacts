import V8Math.CompactPolynomialLp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

open Set Submodule InnerProductSpace MeasureTheory ProbabilityTheory Polynomial Filter
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace V8.RealModel.Ranks
noncomputable section

private theorem polyLp_reflect_sub (μ : Measure PivotInterval) [IsFiniteMeasure μ] (j : ℕ) :
    polyLp μ ((1-X)^j) - (-1:ℝ)^j • monoLp μ j ∈ lowerSpan (monoLp μ) j := by
  have he : polyLp μ ((1-X)^j) =
      ∑ i ∈ Finset.range (j+1), ((-1:ℝ)^i*(j.choose i:ℝ)) • monoLp μ i := by
    rw [show (1-X : Polynomial ℝ) = (-X)+1 by ring, add_pow,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow,mul_one,monoLp]
    rw [neg_pow (X : Polynomial ℝ) i,← (polyLp μ).map_smul, Polynomial.smul_eq_C_mul]
    congr 1
    simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
    ring
  rw [he,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,mul_one,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  exact subset_span (mem_image_of_mem _ (Finset.mem_range.mp hi))

theorem maximal_correlation_of_pivot_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure PivotInterval} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    {T S : Ω → PivotInterval} (hT : MeasurePreserving T P μ) (hS : MeasurePreserving S P μ)
    (hSymm : P.map (fun z => (T z,S z)) = P.map (fun z => (S z,T z)))
    {β : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hβ : ∀ j > 0, |β j| ≤ ρ)
    (hMom : ∀ (p : Polynomial ℝ) (j : ℕ),
      (∫ z, p.eval (T z:ℝ)*(S z:ℝ)^j ∂P) =
        β j*(∫ z, p.eval (T z:ℝ)*(1-(T z:ℝ))^j ∂P))
    (a b : Lp ℝ 2 μ) (hb0 : ⟪b,monoLp μ 0⟫_ℝ = 0) :
    |∫ z, a (T z)*b (S z) ∂P| ≤ ρ*‖a‖*‖b‖ := by
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  let V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 P := (Lp.compMeasurePreservingₗᵢ ℝ S hS).toContinuousLinearMap
  let K := U.adjoint.comp V
  have hU (a : Lp ℝ 2 μ) : U a =ᵐ[P] a ∘ T := Lp.coeFn_compMeasurePreserving a hT
  have hV (a : Lp ℝ 2 μ) : V a =ᵐ[P] a ∘ S := Lp.coeFn_compMeasurePreserving a hS
  have hB (a b : Lp ℝ 2 μ) :
      ⟪a,K b⟫_ℝ = ∫ z, a (T z)*b (S z) ∂P := by
    unfold K
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU a,hV b] with z hu hv
    change U a z = a (T z) at hu
    change V b z = b (S z) at hv
    rw [Real.inner_apply,hu,hv]
  have hSym (a b : Lp ℝ 2 μ) : (∫ z, a (T z)*b (S z) ∂P) =
      ∫ z, a (S z)*b (T z) ∂P := by
    let H (xy : PivotInterval × PivotInterval) := a xy.1*b xy.2
    have hH : Measurable H := ((Lp.stronglyMeasurable a).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)
    have hm := integral_map (μ := P) (hT.measurable.prodMk hS.measurable).aemeasurable hH.aestronglyMeasurable
    have hm' := integral_map (μ := P) (hS.measurable.prodMk hT.measurable).aemeasurable hH.aestronglyMeasurable
    rw [hSymm] at hm
    exact hm.symm.trans hm'
  have hK : (K : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric := by
    intro a b
    change ⟪K a,b⟫_ℝ = ⟪a,K b⟫_ℝ
    calc
      _ = ⟪b,K a⟫_ℝ := real_inner_comm _ _
      _ = ∫ z, b (T z)*a (S z) ∂P := hB b a
      _ = ∫ z, a (T z)*b (S z) ∂P := by rw [hSym b a]; simp_rw [mul_comm]
      _ = _ := (hB a b).symm
  have hKmono (j : ℕ) :
      K (monoLp μ j) = β j • polyLp μ ((1-X)^j) := by
    let W := K (monoLp μ j)-β j • polyLp μ ((1-X)^j)
    have hP (p : Polynomial ℝ) : ⟪polyLp μ p,W⟫_ℝ = 0 := by
      have hpt := hT.quasiMeasurePreserving.ae (polyLp_coe μ p)
      have hps := hS.quasiMeasurePreserving.ae (polyLp_coe μ (X^j))
      have h1 : ⟪polyLp μ p,K (monoLp μ j)⟫_ℝ = ∫ z, p.eval (T z:ℝ)*(S z:ℝ)^j ∂P := by
        rw [hB]
        apply integral_congr_ae
        filter_upwards [hpt,hps] with z hp hs
        change (polyLp μ p) (T z) = p.eval (T z:ℝ) at hp
        change (polyLp μ (X^j)) (S z) = (X^j : Polynomial ℝ).eval (S z:ℝ) at hs
        simp only [monoLp,hp,hs,eval_pow,eval_X]
      have h2 : ⟪polyLp μ p,polyLp μ ((1-X)^j)⟫_ℝ =
          ∫ t, p.eval (t:ℝ)*(1-(t:ℝ))^j ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [polyLp_coe μ p,polyLp_coe μ ((1-X)^j)] with t hp hs
        rw [Real.inner_apply,hp,hs]
        simp only [eval_pow,eval_sub,eval_one,eval_X,mul_comm]
      have mF : Measurable (fun t : PivotInterval => p.eval (t:ℝ)*(1-(t:ℝ))^j) := by fun_prop
      have he := integral_map (μ := P) hT.measurable.aemeasurable mF.aestronglyMeasurable
      rw [hT.map_eq] at he
      unfold W
      rw [inner_sub_right,real_inner_smul_right,h1,h2,he,hMom,sub_self]
    let D : Set (Lp ℝ 2 μ) := {a | ⟪a,W⟫_ℝ = 0}
    have hD : IsClosed D := isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hSub : range (polyLp μ) ⊆ D := by
      rintro _ ⟨p,rfl⟩
      exact hP p
    have hWW : ⟪W,W⟫_ℝ = 0 := closure_minimal hSub hD ((dense_polyLp μ) W)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hWW)
  let lam := fun j => β j*(-1:ℝ)^j
  have hTri (j : ℕ) : K (monoLp μ j)-lam j • monoLp μ j ∈ lowerSpan (monoLp μ) j := by
    unfold lam
    rw [hKmono,← smul_smul,← smul_sub]
    exact Submodule.smul_mem _ _ (polyLp_reflect_sub μ j)
  have hEig (j : ℕ) (hj : 0 < j) : |lam j| ≤ ρ := by
    simpa [lam,abs_mul] using hβ j hj
  have hNorm := symmetric_triangular_dense_norm_bound (monoLp μ) K lam hK hTri
    (dense_monoLp μ) hρ hEig hb0
  rw [← hB]
  exact (abs_real_inner_le_norm a (K b)).trans
    (by simpa only [mul_left_comm ‖a‖,mul_assoc] using mul_le_mul_of_nonneg_left hNorm (norm_nonneg a))

end
end V8.RealModel.Ranks
