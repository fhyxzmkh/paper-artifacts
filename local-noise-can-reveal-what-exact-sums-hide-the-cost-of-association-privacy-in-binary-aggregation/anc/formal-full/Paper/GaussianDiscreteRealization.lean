import Paper.GaussianBodySupportLimit
import Paper.DiagonalGain

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper

open MeasureTheory Set Filter Topology Polynomial
open scoped BigOperators Polynomial RealInnerProductSpace

private theorem normalizedWalshPolynomial_coeff_sum_uniform (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
      (∑ i : Fin (k+1), |(normalizedWalshPolynomial T j).coeff i.val|) ≤ C := by
  classical
  have H (i : Fin (k+1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, |(normalizedWalshPolynomial T j).coeff i.val| ≤ C := by
    have h := Metric.isBounded_range_of_tendsto _ (normalizedWalshPolynomial_coeff_tendsto j i.val)
    obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp h
    refine ⟨max 0 C,le_max_left _ _,fun T => ?_⟩
    have ht : (normalizedWalshPolynomial T j).coeff i.val ∈
        Metric.closedBall (0 : ℝ) C := hC ⟨T,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at ht
    exact ht.trans (le_max_right _ _)
  choose C hC hC' using H
  exact ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i),fun T => Finset.sum_le_sum (fun i _ => hC' i T)⟩

private theorem discreteHermiteLayer_abs_le_uniform (k : ℕ) (j : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (i : Fin (T+1)),
      |discreteHermiteLayer T (j.val+1) i| ≤ C*(1+|layerSignPoint T i|^k) := by
  obtain ⟨C,hC,hbound⟩ := normalizedWalshPolynomial_coeff_sum_uniform k (j.val+1)
  refine ⟨C,hC,fun T i => ?_⟩
  by_cases h : j.val+1 ≤ T
  · have hp : (normalizedWalshPolynomial T (j.val+1)).natDegree ≤ k :=
      (normalizedWalshPolynomial_natDegree_le T _).trans (by omega)
    rw [discreteHermiteLayer_eq_eval_normalizedWalshPolynomial (by omega) h i]
    have he := (powerCoeffEval_coeff_eq_eval hp (layerSignPoint T i)).symm
    rw [he]
    exact (powerCoeffEval_abs_le _ _).trans (mul_le_mul_of_nonneg_right (hbound T) (by positivity))
  · simp [discreteHermiteLayer, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    positivity

private theorem discreteHermiteL2_norm_uniform (k : ℕ) (j : Fin k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℕ, ‖discreteHermiteL2 T (j.val+1)‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := discreteHermiteLayer_abs_le_uniform k j
  let M := ((2*k).factorial : ℝ)*(2*Real.exp (1/2))
  let B := 2*C^2*(1+M)
  have hM : 0 ≤ M := by unfold M; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B+1,by positivity,fun T => ?_⟩
  let f := discreteHermiteL2 T (j.val+1)
  have hp (i : Fin (T+1)) : (f i)^2 ≤ 2*C^2*(1+|layerSignPoint T i|^(2*k)) := by
    let u := |layerSignPoint T i|^k
    have hu : 0 ≤ u := pow_nonneg (abs_nonneg _) _
    have h := hbound T i
    change |discreteHermiteLayer T (j.val+1) i| ≤ C*(1+u) at h
    rw [← discreteHermiteL2_apply] at h
    have h₂ : |f i|^2 ≤ (C*(1+u))^2 := pow_le_pow_left₀ (abs_nonneg _) h _
    rw [sq_abs, mul_pow] at h₂
    have h₃ : (1+u)^2 ≤ 2*(1+u^2) := by nlinarith [sq_nonneg (u-1)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)
    refine h₂.trans (h₄.trans_eq ?_)
    unfold u
    rw [← pow_mul,show k*2 = 2*k by omega]
    ring
  have hI := (Lp.memLp f).integrable_sq
  have hP := (layerReference_memLp T 1 (fun i => |layerSignPoint T i|^(2*k))).integrable le_rfl
  have hQ : (∫ i, |layerSignPoint T i|^(2*k) ∂layerReference T) ≤ M := by
    rw [← integral_map (measurable_of_finite (layerSignPoint T)).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => |x|^(2*k))
        ((layerReference T).map (layerSignPoint T)) by fun_prop), layerReference_map_layerSignPoint]
    exact integral_normalizedSignProbability_abs_pow_le T (2*k)
  have hquad : ‖f‖^2 ≤ B := by
    calc
      _ = ∫ i, (f i)^2 ∂layerReference T := by
        rw [← real_inner_self_eq_norm_sq,L2.inner_def]
        simp only [realScalar_inner,pow_two]
      _ ≤ ∫ i, 2*C^2*(1+|layerSignPoint T i|^(2*k)) ∂layerReference T :=
        integral_mono hI (((integrable_const 1).add hP).const_mul _) hp
      _ ≤ _ := by
        unfold B
        have hc : (∫ _ : Fin (T+1), (1 : ℝ) ∂layerReference T) = 1 := by simp
        rw [integral_const_mul,integral_add (integrable_const _) hP,hc]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hQ _) (by positivity)
  change ‖f‖ ≤ B+1
  nlinarith [sq_nonneg (‖f‖-1)]

theorem gaussian_discrete_HermiteL2_norm_uniform (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ j : Fin k, ‖gaussianHermiteL2 (j.val+1)‖ ≤ B) ∧
      (∀ (T : ℕ) (j : Fin k), ‖discreteHermiteL2 T (j.val+1)‖ ≤ B) := by
  classical
  choose C hC hCT using discreteHermiteL2_norm_uniform k
  let B := ∑ j : Fin k, (C j+‖gaussianHermiteL2 (j.val+1)‖)
  have hb (j : Fin k) : 0 ≤ C j+‖gaussianHermiteL2 (j.val+1)‖ := add_nonneg (hC j) (norm_nonneg _)
  refine ⟨B,Finset.sum_nonneg (fun j _ => hb j),?_,?_⟩
  · intro j
    exact (le_add_of_nonneg_left (hC j)).trans
      (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j))
  · intro T j
    exact (hCT j T).trans ((le_add_of_nonneg_right (norm_nonneg (gaussianHermiteL2 (j.val+1)))).trans
      (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)))

theorem eventually_mem_discreteHermiteMomentBody {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {x : Fin k → ℝ} (hx : x ∈ interior (gaussianMomentBody k R)) :
    ∀ᶠ T : ℕ in atTop, x ∈ discreteHermiteMomentBody T k R := by
  obtain ⟨B,hB,hf,hg⟩ := gaussian_discrete_HermiteL2_norm_uniform k
  let f := fun j : Fin k => gaussianHermiteL2 (j.val+1)
  let g := fun T (j : Fin k) => discreteHermiteL2 T (j.val+1)
  have hp (l : StrongDual ℝ (Fin k → ℝ)) : Tendsto (fun T : ℕ =>
      supportProfile (layerReference T) R (l2LinearObservable (g T) l)
        (compactSupport (gaussianMomentBody k R) l)) atTop (𝓝 0) := by
    have hz := supportProfile_compactSupport_l2MomentBody f hR l
    have hh := tendsto_discreteHermite_supportProfile hR (compactSupport (gaussianMomentBody k R) l) l
    exact hz ▸ hh
  exact eventually_mem_l2MomentBody_of_profile hR hB f g hf hg hp hx

theorem eventually_layer_mask_of_gaussian_interior {k : ℕ} (hk : 0 < k) {ε m : ℝ}
    (hε : 0 ≤ ε) (hm : hermiteMomentCurve k m ∈ interior (gaussianMomentBody k (Real.exp ε))) :
    ∀ᶠ T : ℕ in atTop, ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel ε ∧
      ∀ I : Finset (Fin T), I.card ≤ k → q.moment I = (m/Real.sqrt T)^I.card := by
  filter_upwards [eventually_mem_discreteHermiteMomentBody (Real.one_le_exp_iff.mpr hε) hm,
    eventually_ge_atTop k] with T hT hkT
  exact exists_layer_mask_of_discreteHermiteMomentBody (hk.trans_le hkT) hkT hT

theorem diagonal_gaussian_layer_masks {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    {M : ℝ} (hM : 0 < M)
    (hInterior : ∀ m ∈ Ioo (0 : ℝ) M,
      hermiteMomentCurve k m ∈ interior (gaussianMomentBody k (Real.exp ε))) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 M) ∧
      ∀ᶠ T : ℕ in atTop, m T ∈ Ioo (0 : ℝ) M ∧
        ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel ε ∧
          ∀ I : Finset (Fin T), I.card ≤ k → q.moment I = (m T/Real.sqrt T)^I.card := by
  let P (T : ℕ) (a : ℝ) := ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel ε ∧
    ∀ I : Finset (Fin T), I.card ≤ k → q.moment I = (a/Real.sqrt T)^I.card
  exact exists_diagonal_gain hM P (fun m hm =>
    eventually_layer_mask_of_gaussian_interior hk hε (hInterior m hm))

end Paper

