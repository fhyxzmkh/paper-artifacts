import V8Math.SymmetricTriangular
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Set Submodule InnerProductSpace MeasureTheory Polynomial
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.Ranks
noncomputable section

theorem symmetric_triangular_dense_norm_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (K : E →L[ℝ] E) (lam : ℕ → ℝ)
    (hK : (K : E →ₗ[ℝ] E).IsSymmetric)
    (hTri : ∀ i, K (v i)-lam i • v i ∈ lowerSpan v i)
    (hv : Dense (span ℝ (range v) : Set E))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hEigAbs : ∀ i > 0, |lam i| ≤ ρ)
    {x : E} (hx0 : ⟪x,v 0⟫_ℝ = 0) :
    ‖K x‖ ≤ ρ*‖x‖ := by
  let c (y : E) := y-(⟪y,v 0⟫_ℝ/‖v 0‖^2) • v 0
  have cm : Continuous c := by unfold c; fun_prop
  have ca (y : E) : ⟪c y,v 0⟫_ℝ = 0 := by
    by_cases hy : v 0 = 0
    · simp [hy]
    · have hN : ‖v 0‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
      unfold c
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ hN,sub_self]
  let W := span ℝ (range v)
  have hmem (y : E) (hy : y ∈ W) : c y ∈ W :=
    W.sub_mem hy (W.smul_mem _ (subset_span (mem_range_self 0)))
  let S : Set E := {y | ‖K (c y)‖ ≤ ρ*‖c y‖}
  have hS : IsClosed S := isClosed_le (continuous_norm.comp (K.continuous.comp cm))
    (continuous_const.mul (continuous_norm.comp cm))
  have hsub : (W : Set E) ⊆ S := fun y hy =>
    symmetric_triangular_norm_bound v K.toLinearMap lam hK hTri hρ hEigAbs (hmem y hy) (ca y)
  have hx : x ∈ S := (closure_minimal hsub hS) (hv x)
  change ‖K (c x)‖ ≤ ρ*‖c x‖ at hx
  simpa only [c,hx0,zero_div,zero_smul,sub_zero] using hx

abbrev PivotInterval := Set.Icc (0:ℝ) 1

def polyLp (μ : Measure PivotInterval) [IsFiniteMeasure μ] :
    Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom (Icc (0:ℝ) 1)).toLinearMap

def monoLp (μ : Measure PivotInterval) [IsFiniteMeasure μ] (j : ℕ) : Lp ℝ 2 μ :=
  polyLp μ (X^j)

private theorem polyLp_mem_span (μ : Measure PivotInterval) [IsFiniteMeasure μ] (p : Polynomial ℝ) :
    polyLp μ p ∈ span ℝ (range (monoLp μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul]
    exact Submodule.smul_mem _ _ (subset_span (mem_range_self j))

theorem dense_polyLp (μ : Measure PivotInterval) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (polyLp μ) := by
  let T : C(PivotInterval,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hT : DenseRange T := ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)
  have hD : Dense (polynomialFunctions (Icc (0:ℝ) 1) : Set C(PivotInterval,ℝ)) := by
    intro g
    rw [← Subalgebra.topologicalClosure_coe,polynomialFunctions.topologicalClosure]
    trivial
  apply (hT.dense_image T.continuous hD).mono
  rintro _ ⟨g,⟨p,hp⟩,rfl⟩
  exact ⟨p,congrArg T hp.2⟩

theorem dense_monoLp (μ : Measure PivotInterval) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    Dense (span ℝ (range (monoLp μ)) : Set (Lp ℝ 2 μ)) :=
  (dense_polyLp μ).mono (range_subset_iff.mpr (polyLp_mem_span μ))

theorem polyLp_coe (μ : Measure PivotInterval) [IsFiniteMeasure μ] (p : Polynomial ℝ) :
    polyLp μ p =ᵐ[μ] fun t => p.eval t := by
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (p.toContinuousMapOn (Icc (0:ℝ) 1))

end
end V8.RealModel.Ranks
