import V8Math.ProjectedProduct
import V8Math.ProjectedColumn
import V8Math.ProjectedResponseFTC

open Real MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 280000

namespace V8.RealModel
noncomputable section

private theorem projected_diagonal_update {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (B : J → I → ℝ) (s : ℝ → ℝ) (i : I) (x : I → ℝ) (u : ℝ) :
    proxyDiagonal (gramEntry B) s (Function.update x i u) =
      proxyDiagonal (gramEntry B) s x - leverage B i*s (x i) + leverage B i*s u := by
  have hdiag : gramEntry B i i = leverage B i := by
    simp [gramEntry,readColumn,rowRead,leverage,pow_two]
  have h₁ := Finset.sum_erase_add Finset.univ
    (fun j => gramEntry B j j*s (Function.update x i u j)) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add Finset.univ (fun j => gramEntry B j j*s (x j)) (Finset.mem_univ i)
  have he : (∑ j ∈ Finset.univ.erase i, gramEntry B j j*s (Function.update x i u j)) =
      ∑ j ∈ Finset.univ.erase i, gramEntry B j j*s (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1 u x]
  rw [he,Function.update_self,hdiag] at h₁
  rw [hdiag] at h₂
  unfold proxyDiagonal
  linarith only [h₁,h₂]

theorem projected_off_column_score_lp {I J : Type} [Fintype I] [Fintype J]
    {P : Measure ℝ} [IsProbabilityMeasure P] (B : J → I → ℝ)
    {ρ v : ℝ → ℝ} (hρ : CenterTerm P ρ) (hv : CenterTerm P v) (i : I) :
    MemLp (fun x => projectedOffVelocity B v i x*ρ (x i)) 2 (repetitions I P) := by
  classical
  simp_rw [projectedOffVelocity,Finset.sum_mul,mul_assoc]
  refine memLp_finsetSum _ fun j hj => ?_
  exact (proxy_prod_lp hv.lp hρ.lp hv.meas hρ.meas (Finset.mem_erase.mp hj).1).const_mul _

/-- Integrating report i first gives the row i term of the off-diagonal drift formula. -/
theorem projected_off_conditional_column {n : ℕ} {J : Type} [Fintype J] {P : Measure ℝ}
    [IsProbabilityMeasure P] (B : J → Fin (n+1) → ℝ)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    {s ρ v : ℝ → ℝ} (hs : CenterTerm P s) (hρ : CenterTerm P ρ) (hv : CenterTerm P v)
    (i : Fin (n+1)) (y : ℝ) :
    (∫ x, projectedOffVelocity B v i x*ρ (x i)*
        projectedKernelSlope θ ψ (proxyDiagonal (gramEntry B) s x+y) ∂repetitions (Fin (n+1)) P) =
      ∫ x, projectedOffVelocity B v i x *
        (∫ t in (0:ℝ)..leverage B i, projectedResponse θ ψ P ρ s t
          (proxyDiagonal (gramEntry B) s x+y-leverage B i*s (x i))) ∂repetitions (Fin (n+1)) P := by
  have hDiag : MemLp (fun x => proxyDiagonal (gramEntry B) s x+y) 2 (repetitions (Fin (n+1)) P) :=
    (proxy_diag_lp (gramEntry B) hs).add (memLp_const y)
  have hI : Integrable (fun x => projectedOffVelocity B v i x*ρ (x i)*
      projectedKernelSlope θ ψ (proxyDiagonal (gramEntry B) s x+y)) (repetitions (Fin (n+1)) P) :=
    (projected_off_column_score_lp B hρ hv i).integrable_mul (projected_kernel_slope_lp hθ hψ hDiag)
  rw [projected_integral_update i hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hU (u : ℝ) : projectedOffVelocity B v i (Function.update x i u) = projectedOffVelocity B v i x :=
    projected_off_velocity_other_coordinates B v (fun j hj => Function.update_of_ne hj u x)
  simp_rw [hU,Function.update_self,projected_diagonal_update B s i x,
    show ∀ a d c : ℝ, a-d+c+y = (a+y-d)+c from fun a d c => by ring,
    mul_assoc (projectedOffVelocity B v i x),integral_const_mul]
  rw [projected_response_integral hθ hψ hρ hs]

end
end V8.RealModel
