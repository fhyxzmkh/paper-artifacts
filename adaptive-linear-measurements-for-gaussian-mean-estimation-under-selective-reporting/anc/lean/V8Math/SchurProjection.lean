import V8Math.GaussianCenter
import V8Math.PosteriorGram
import V8Math.FixedProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {U : I → J → ℝ} {d : I → ℝ}

variable {g : I → ℝ → ℝ} {K : ℝ} {n : ℕ}

def axisMean (g : I → ℝ → ℝ) (i : I) := ∫ x, g i x ∂standardG

omit [Fintype I] in
theorem axisTransform_center (U : I → J → ℝ) (g : I → ℝ → ℝ) (x : J → ℝ) :
    axisTransform U (fun i => centerAtG (g i)) x =
    axisTransform U g x - axisMean g := rfl

theorem GramBound.read_second (h : GramBound U d)
    (hu : ∀ i, rowRead (U i) (U i) = 1) (hg : ∀ i, MemLp (g i) 2 standardG)
    (hk : ∀ i, d i * (∫ x, centerAtG (g i) x^2 ∂standardG) ≤ K) (w : I → ℝ) :
    (∫ x, rowRead w (axisTransform U g x)^2 ∂gaussianRows J) ≤
      2*(K*vectorEnergy w)+2*rowRead w (axisMean g)^2 := by
  let z := fun x => rowRead w (axisTransform U (fun i => centerAtG (g i)) x)
  have hi : Integrable (fun x => z x^2) (gaussianRows J) :=
    (axisTransform_lp hu (fun i => centerAtG_lp (hg i)) w).integrable_sq
  have hj : Integrable (fun x => 2*z x^2+2*rowRead w (axisMean g)^2) (gaussianRows J) :=
    (hi.const_mul _).add (integrable_const _)
  refine (integral_mono (axisTransform_lp hu hg w).integrable_sq hj (fun x => ?_)).trans ?_
  · unfold z
    rw [axisTransform_center,rowRead_snd_sub]
    nlinarith [sq_nonneg (rowRead w (axisTransform U g x)-2*rowRead w (axisMean g))]
  · rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h.center_covariance hu hg hk w)
      (by norm_num)) _

theorem projection_as_reads {B : Fin n → I → ℝ} {k : ℕ} {C : Fin k → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) (x : I → ℝ) :
    vectorEnergy (pathProjection B x) = ∑ i, rowRead (C i) x ^ 2 := by
  rw [pathProjection_span he ho,ho.block.energy,vectorEnergy_eq]
  rfl

theorem GramBound.projection (h : GramBound U d)
    (hu : ∀ i, rowRead (U i) (U i) = 1) (hg : ∀ i, MemLp (g i) 2 standardG)
    (hK : 0 ≤ K) (hk : ∀ i, d i * (∫ x, centerAtG (g i) x^2 ∂standardG) ≤ K)
    (B : Fin n → I → ℝ) :
    (∫ x, vectorEnergy (pathProjection B (axisTransform U g x)) ∂gaussianRows J) ≤
      2*K*n+2*vectorEnergy (axisMean g) := by
  classical
  obtain ⟨k,hk',C,ho,he⟩ := exists_ortho_rows B
  rw [Fintype.card_fin] at hk'
  simp_rw [projection_as_reads he ho]
  rw [integral_finsetSum _ (fun i _ => (axisTransform_lp hu hg (C i)).integrable_sq)]
  refine (Finset.sum_le_sum (fun i _ => h.read_second hu hg hk (C i))).trans ?_
  have hv (i) : vectorEnergy (C i) = 1 := (ho i i).trans (ite_eq_left rfl)
  rw [Finset.sum_add_distrib,← Finset.mul_sum (a := 2) (f := fun i => rowRead (C i) (axisMean g)^2),
    ← projection_as_reads he ho]
  simp only [hv,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : (k:ℝ) ≤ n := by exact_mod_cast hk'
  linarith only [pathProjection_contract B (axisMean g),mul_le_mul_of_nonneg_left hh hK]

end
end V8.RealModel
