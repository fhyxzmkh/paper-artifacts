import V8Math.ComplexSmoothing

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k : ℕ} {f : ℝ → ℂ}

theorem averageRows_ortho (hk : 0 < k) : OrthoRows (fun _ : Unit => sumRow k) := by
  intro i j
  simpa only [Subsingleton.elim i j,↓reduceIte,sq] using sumRow_norm hk

def tensorFock (hk : 0 < k) (hf : MemLp f 2 standardG) : FockL2 Unit :=
  fockIsometry Unit (complexProject (averageRows_ortho hk)
    (productVector (f := fun _ : Fin k => f) (fun _ => hf)))

theorem tensorFock_ae (hk : 0 < k) (hf : MemLp f 2 standardG) :
    (fun z => tensorFock hk hf z) =ᵐ[complexRows Unit]
      fun z => (scalarTransform f (z () / (√(k:ℝ):ℂ)))^k := by
  refine (fockEvaluation_ae _).trans (ae_of_all _ ?_)
  intro z
  rw [fock_product_value]
  have e (i : Fin k) : complexColumn (fun _ : Unit => sumRow k) z i = z ()/(√(k:ℝ):ℂ) := by
    simp [complexColumn,sumRow,div_eq_mul_inv]
  simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem complexProject_bound {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → ι → ℝ}
    (ho : OrthoRows B) (v : ComplexL2 ι) : ‖complexProject ho v‖ ≤ ‖v‖ := by
  apply ((complexProject ho).le_opNorm v).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [complexProject,ContinuousLinearMap.adjoint.norm_map]
  exact LinearIsometry.norm_toContinuousLinearMap_le _

theorem tensorFock_bound (hk : 0 < k) (hf : MemLp f 2 standardG) :
    ‖tensorFock hk hf‖ ≤ (√(∫ y, ‖f y‖^2 ∂standardG))^k := by
  rw [tensorFock,LinearIsometry.norm_map]
  apply (complexProject_bound _ _).trans
  let v := productVector (f := fun _ : Fin k => f) (fun _ => hf)
  have he : ‖v‖^2 = (∫ y, ‖f y‖^2 ∂standardG)^k := by
    have h := integral_fintype_prod_eq_pow (ι := Fin k) (μ := standardG)
      (fun x => ‖f x‖^2)
    rw [Fintype.card_fin] at h
    rw [← complexLp_energy]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [(gaussian_complex_product_lp (f := fun _ : Fin k => f)
      (fun _ => hf)).coeFn_toLp] with y hy
    change v y = ∏ i, f (y i) at hy
    rw [hy,norm_prod,Finset.prod_pow]
  have hp : 0 ≤ ∫ y, ‖f y‖^2 ∂standardG := integral_nonneg (fun _ => sq_nonneg _)
  change ‖v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (√(∫ y, ‖f y‖^2 ∂standardG))^k)).mp
  rw [he,← pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hp]

theorem tensorFock_mean (hk : 0 < k) (hf : MemLp f 2 standardG) :
    inner ℂ (fockExponential (fun _ : Unit => 0)) (tensorFock hk hf) =
      (∫ y, f y ∂standardG)^k := by
  rw [tensorFock,← fockIsometry_tilt,LinearIsometry.inner_map_map]
  have hh : complexRowTilt (fun _ : Unit => 0) =
      complexVector (fun _ : Unit => (starRingEnd ℂ) 0) := by simp [complexRowTilt]
  rw [hh]
  change fockEvaluation (complexProject (averageRows_ortho hk)
    (productVector (f := fun _ : Fin k => f) (fun _ => hf))) (fun _ => 0) = _
  rw [fock_product_value]
  simp [complexColumn,scalarTransform_zero]

end
end V8.RealModel
