import V8Math.CircleModes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def vectorPolynomial (s : Finset ℕ) (v : ℕ → E) (z : ℂ) := ∑ j ∈ s, z^j • v j

theorem planePoint_slice_cont (r : ℝ) : Continuous (planePoint r) :=
  continuous_const.mul phaseVector_cont

theorem polynomial_cont (s : Finset ℕ) (v : ℕ → E) (r : ℝ) :
    Continuous (fun θ => vectorPolynomial s v (planePoint r θ)) :=
  continuous_finsetSum s (fun k _ => ((planePoint_slice_cont r).pow k).smul continuous_const)

theorem polynomial_square (s : Finset ℕ) (v : ℕ → E) (z : ℂ) :
    ((‖vectorPolynomial s v z‖^2:ℝ):ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, conj (z^j)*z^k*inner ℂ (v j) (v k) := by
  rw [show ((‖vectorPolynomial s v z‖^2:ℝ):ℂ) =
      inner ℂ (vectorPolynomial s v z) (vectorPolynomial s v z) by
        rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl]
  unfold vectorPolynomial
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left,inner_smul_right,mul_assoc]

theorem vector_circle_parseval (s : Finset ℕ) (v : ℕ → E) (r : ℝ) :
    (∫ θ, ‖vectorPolynomial s v (planePoint r θ)‖^2 ∂fullAngle) =
      2*π*∑ j ∈ s, r^(2*j)*‖v j‖^2 := by
  let g := fun j k θ => conj (planePoint r θ^j)*planePoint r θ^k*inner ℂ (v j) (v k)
  have hi (j k) : Integrable (g j k) fullAngle := by
    have h := planePoint_slice_cont r
    have hc : Continuous (g j k) := by unfold g;fun_prop
    exact hc.integrableOn_Icc
  have hi' (j) : Integrable (fun θ => ∑ k ∈ s, g j k θ) fullAngle :=
    integrable_finsetSum _ (fun k _ => hi _ _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [polynomial_square]
  rw [integral_finsetSum s (fun j _ => hi' j),Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum s (fun k _ => hi j k)]
  simp only [g,integral_mul_const,planePoint_pair_integral,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq_of_mem s j _ hj,show inner ℂ (v j) (v j) = (‖v j‖:ℂ)^2 by
    rw [inner_self_eq_norm_sq_to_K];rfl]
  push_cast
  ring

theorem vector_circle_bound (s : Finset ℕ) (v : ℕ → E) {r A : ℝ} (hr : 0 ≤ r)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖vectorPolynomial s v z‖^2 ≤ A) :
    ∑ j ∈ s, r^(2*j)*‖v j‖^2 ≤ A := by
  have h0 : Integrable (fun θ => ‖vectorPolynomial s v (planePoint r θ)‖^2) fullAngle :=
    ((polynomial_cont s v r).norm.pow 2).integrableOn_Icc
  have h1 : Integrable (fun _ => A) fullAngle := continuous_const.integrableOn_Icc
  have h := integral_mono h0 h1 (fun θ => hb _ (by
    rw [planePoint,norm_mul,phaseVector_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr]))
  rw [vector_circle_parseval,fullAngle_const] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end V8.RealModel
