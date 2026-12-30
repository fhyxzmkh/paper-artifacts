import Paper.LayerReferenceNormal
import Paper.WalshLevelGaussian
import Paper.GaussianHermiteDirections
import Paper.ProfilePolynomialLimit

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped BigOperators Polynomial RealInnerProductSpace ENNReal

theorem normalizedWalshPolynomial_natDegree_le (T j : ℕ) : (normalizedWalshPolynomial T j).natDegree ≤ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [normalizedWalshPolynomial]
  | one => simp [normalizedWalshPolynomial]
  | more j h₀ h₁ =>
    rw [normalizedWalshPolynomial]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    apply max_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · exact (natDegree_C_mul_le _ _).trans (by omega)

theorem layerIndex_surjective (T : ℕ) : Function.Surjective (@layerIndex T) := by
  classical
  intro k
  have hk : k.val ≤ T := by omega
  obtain ⟨S,hS⟩ : ((Finset.univ : Finset (Fin T)).powersetCard k.val).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  refine ⟨(rowNegativeEquiv T).symm S,Fin.ext ?_⟩
  change (rowNegativeEquiv T ((rowNegativeEquiv T).symm S)).card = k.val
  rw [Equiv.apply_symm_apply]
  exact (Finset.mem_powersetCard.mp hS).2

theorem discreteHermiteLayer_eq_eval_normalizedWalshPolynomial {T j : ℕ} (hT : 0 < T)
    (hj : j ≤ T) (i : Fin (T+1)) :
    discreteHermiteLayer T j i = (normalizedWalshPolynomial T j).eval (layerSignPoint T i) := by
  obtain ⟨u,rfl⟩ := layerIndex_surjective T i
  rw [← normalizedSignSum_eq_layerSignPoint, normalizedWalshPolynomial_eval hT u j hj]
  unfold discreteHermiteLayer normalizedWalshLevel walshLevelSum
  rw [layerPolynomial_coeff_eq_walshSum]
  ring

theorem powerCoeffEval_coeff_eq_eval {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (x : ℝ) :
    powerCoeffEval (fun j : Fin (d+1) => p.coeff j.val) x = p.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), powerCoeffEval]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => p.coeff j*x^j) (d+1)

private theorem eval_sum_C_mul {k : ℕ} (a : Fin k → ℝ) (p : Fin k → ℝ[X]) (x : ℝ) :
    (∑ j, C (a j)*p j).eval x = ∑ j, a j*(p j).eval x := by
  change (Polynomial.evalRingHom x) (∑ j, C (a j)*p j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (C (a j)*p j).eval x = _
  rw [Polynomial.eval_mul,Polynomial.eval_C]

private theorem bounded_degree_dual_sum {k : ℕ} (a : Fin k → ℝ) (p : Fin k → ℝ[X])
    (hp : ∀ j, (p j).natDegree ≤ k) : (∑ j, C (a j)*p j).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_C_mul_le _ _).trans (hp j))

theorem stdGaussian_integrable_abs_pow (m : ℕ) :
    Integrable (fun x : ℝ => |x|^m) standardGaussian := by
  have h : MemLp id (m : ℝ≥0∞) standardGaussian :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) _ (by simp)
  simpa only [Real.norm_eq_abs, id_eq] using h.integrable_norm_pow'

private theorem gaussianHermitePolynomial_degree_le (j : ℕ) : (realHermitePolynomial j).natDegree ≤ j :=
  natDegree_map_le.trans (le_of_eq Polynomial.natDegree_hermite)

private theorem dual_polynomial_coeff_tendsto {k : ℕ} (a : Fin k → ℝ) (j : ℕ) :
    Tendsto (fun T : ℕ => (∑ i, C (a i)*normalizedWalshPolynomial T (i.val+1)).coeff j) atTop
      (𝓝 ((∑ i, C (a i)*realHermitePolynomial (i.val+1)).coeff j)) := by
  classical
  have he (s : Finset (Fin k)) :
      Tendsto (fun T : ℕ => (∑ i ∈ s, C (a i)*normalizedWalshPolynomial T (i.val+1)).coeff j) atTop
        (𝓝 ((∑ i ∈ s, C (a i)*realHermitePolynomial (i.val+1)).coeff j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      simp only [Finset.sum_insert hi,Polynomial.coeff_add,Polynomial.coeff_C_mul]
      exact ((normalizedWalshPolynomial_coeff_tendsto (i.val+1) j).const_mul (a i)).add hs
  exact he Finset.univ

/-- Every fixed linear combination of discrete Hermite observables has the
Gaussian support-profile limit at every fixed candidate support value. -/
theorem tendsto_discrete_polynomial_supportProfile {k : ℕ} (a : Fin k → ℝ) {R : ℝ}
    (hR : 1 ≤ R) (b : ℝ) :
    Tendsto (fun T : ℕ => supportProfile (layerReference T) R
      (fun i => ∑ j, a j*discreteHermiteLayer T (j.val+1) i) b) atTop
      (𝓝 (supportProfile standardGaussian R
        (fun x => ∑ j, a j*(realHermitePolynomial (j.val+1)).eval x) b)) := by
  let p (T : ℕ) : ℝ[X] := ∑ j, C (a j)*normalizedWalshPolynomial T (j.val+1)
  let q : ℝ[X] := ∑ j, C (a j)*realHermitePolynomial (j.val+1)
  have hp (T : ℕ) : (p T).natDegree ≤ k := bounded_degree_dual_sum a _
    (fun j => (normalizedWalshPolynomial_natDegree_le T _).trans (by omega))
  have hq : q.natDegree ≤ k := bounded_degree_dual_sum a _
    (fun j => (gaussianHermitePolynomial_degree_le _).trans (by omega))
  let B := max (((k+1).factorial : ℝ)*(2*Real.exp (1/2)))
    (∫ x : ℝ, |x|^(k+1) ∂standardGaussian)
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have H := tendsto_integral_scalarSupportProfile_of_coeff tendsto_normalizedSignProbability
    (a := fun T (j : Fin (k+1)) => (p T).coeff j.val)
    (a₀ := fun j : Fin (k+1) => q.coeff j.val)
    (fun j => dual_polynomial_coeff_tendsto a j.val) hR hB b
    (fun T => integrable_normalizedSignProbability T _ (by fun_prop))
    (stdGaussian_integrable_abs_pow (k+1))
    (fun T => (integral_normalizedSignProbability_abs_pow_le T (k+1)).trans (le_max_left _ _))
    (le_max_right _ _)
  have hlimValue : (∫ x, scalarSupportProfile R b (powerCoeffEval (fun j : Fin (k+1) => q.coeff j.val) x)
      ∂(standardNormalProbability : Measure ℝ)) =
      supportProfile standardGaussian R (fun x => ∑ j, a j*(realHermitePolynomial (j.val+1)).eval x) b := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change scalarSupportProfile R b (powerCoeffEval (fun j : Fin (k+1) => q.coeff j.val) x) =
        scalarSupportProfile R b (∑ j, a j*(realHermitePolynomial (j.val+1)).eval x)
      rw [powerCoeffEval_coeff_eq_eval hq]
      rw [show q.eval x = _ from eval_sum_C_mul a _ x]
  rw [hlimValue] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with T hT
  have hT₀ : 0 < T := by omega
  rw [← layerReference_map_layerSignPoint,integral_map (measurable_of_finite _).aemeasurable
    ((continuous_scalarSupportProfile_eval _ _ _).aestronglyMeasurable)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun i => ?_
  change scalarSupportProfile R b
    (powerCoeffEval (fun j : Fin (k+1) => (p T).coeff j.val) (layerSignPoint T i)) =
      scalarSupportProfile R b (∑ j, a j*discreteHermiteLayer T (j.val+1) i)
  rw [powerCoeffEval_coeff_eq_eval (hp T)]
  have he (j : Fin k) := discreteHermiteLayer_eq_eval_normalizedWalshPolynomial hT₀
    (show j.val+1 ≤ T by omega) i
  rw [show (p T).eval (layerSignPoint T i) = _ from eval_sum_C_mul a _ _]
  simp only [he]

end Paper

