import Paper.DiscreteHermiteLayer
import Paper.L2MomentBody
import Paper.MomentCurve
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

noncomputable def layerReferenceMass (T : ℕ) (k : Fin (T+1)) : ℝ :=
  (T.choose k.val : ℝ)/(2 : ℝ)^T

theorem layerReferenceMass_pos (T : ℕ) (k : Fin (T+1)) : 0 < layerReferenceMass T k := by
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.choose_pos (by omega : k.val ≤ T)

theorem layerReferenceMass_sum (T : ℕ) : ∑ k, layerReferenceMass T k = 1 := by
  have hs : (∑ k : Fin (T+1), (T.choose k.val : ℝ)) = (2 : ℝ)^T := by
    simpa [cube_card,nsmul_eq_mul] using (sum_by_layers (T := T) (fun _ => (1 : ℝ))).symm
  unfold layerReferenceMass
  rw [← Finset.sum_div,hs,div_self (by positivity)]

noncomputable def layerReferencePMF (T : ℕ) : PMF (Fin (T+1)) :=
  PMF.ofFinset (fun k => ENNReal.ofReal (layerReferenceMass T k)) Finset.univ (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (layerReferenceMass_pos T k).le),
      layerReferenceMass_sum,ENNReal.ofReal_one]) (by simp)

noncomputable def layerReference (T : ℕ) : Measure (Fin (T+1)) := (layerReferencePMF T).toMeasure

instance (T : ℕ) : IsProbabilityMeasure (layerReference T) := by
  unfold layerReference
  infer_instance

theorem layerReference_apply_singleton (T : ℕ) (k : Fin (T+1)) :
    layerReference T {k} = ENNReal.ofReal (layerReferenceMass T k) :=
  (layerReferencePMF T).toMeasure_apply_singleton k (MeasurableSet.singleton _)

theorem layerReference_ae_iff (T : ℕ) (p : Fin (T+1) → Prop) :
    (∀ᵐ k ∂layerReference T, p k) ↔ ∀ k, p k := by
  constructor
  · intro h k
    by_contra hn
    have hs : ({k} : Set (Fin (T+1))) ⊆ {x | ¬ p x} := singleton_subset_iff.mpr hn
    have hh := measure_mono (μ := layerReference T) hs
    rw [ae_iff] at h
    rw [h,layerReference_apply_singleton,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hh
    exact (not_le_of_gt (layerReferenceMass_pos T k)) hh
  · exact Filter.Eventually.of_forall

theorem layerReference_memLp (T : ℕ) (p : ℝ≥0∞) (f : Fin (T+1) → ℝ) :
    MemLp f p (layerReference T) := by
  refine MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ k, ‖f k‖) ?_
  exact Filter.Eventually.of_forall
    (fun k => Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ k))

theorem integral_layerReference (T : ℕ) (f : Fin (T+1) → ℝ) :
    (∫ k, f k ∂layerReference T) = ∑ k, layerReferenceMass T k*f k := by
  rw [integral_fintype ((layerReference_memLp T 1 f).integrable le_rfl)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Measure.real_def,layerReference_apply_singleton,
    ENNReal.toReal_ofReal (layerReferenceMass_pos T k).le,smul_eq_mul]

noncomputable def discreteHermiteL2 (T j : ℕ) : Lp ℝ 2 (layerReference T) :=
  (layerReference_memLp T 2 (discreteHermiteLayer T j)).toLp _

theorem discreteHermiteL2_apply (T j : ℕ) (k : Fin (T+1)) :
    discreteHermiteL2 T j k = discreteHermiteLayer T j k :=
  (layerReference_ae_iff T _).1
    (layerReference_memLp T 2 (discreteHermiteLayer T j)).coeFn_toLp k

noncomputable def discreteHermiteMomentBody (T k : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  l2MomentBody (layerReference T) R (fun j : Fin k => discreteHermiteL2 T (j.val+1))

theorem l2MomentVector_eq_weightedDiscreteHermite (T k : ℕ) (w : Lp ℝ 2 (layerReference T))
    (j : Fin k) :
    l2MomentVector (layerReference T) (fun i : Fin k => discreteHermiteL2 T (i.val+1)) w j =
      weightedDiscreteHermite T (j.val+1) w := by
  have hc (i : Fin (T+1)) : constL2 (layerReference T) 1 i = 1 :=
    (layerReference_ae_iff T _).1 (coe_constL2 (layerReference T) 1) i
  unfold l2MomentVector weightedDiscreteHermite
  rw [L2.inner_def,L2.inner_def,integral_layerReference,integral_layerReference]
  simp only [realScalar_inner,hc,one_mul,discreteHermiteL2_apply,layerReferenceMass]
  have he (f : Fin (T+1) → ℝ) :
      (∑ i, (T.choose i.val : ℝ)/(2 : ℝ)^T*f i) =
        (∑ i, (T.choose i.val : ℝ)*f i)/(2 : ℝ)^T := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_mul_eq_mul_div]
  simp only [mul_comm (discreteHermiteLayer T (j.val+1) _)]
  rw [he (fun i => w i*discreteHermiteLayer T (j.val+1) i),he (fun i => w i),div_div_div_cancel_right₀
    (show (2 : ℝ)^T ≠ 0 by positivity)]

theorem exists_layer_mask_of_discreteHermiteMomentBody {T k : ℕ} (hT : 0 < T) (hkT : k ≤ T)
    {ε m : ℝ} (hm : hermiteMomentCurve k m ∈ discreteHermiteMomentBody T k (Real.exp ε)) :
    ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel ε ∧
      ∀ I : Finset (Fin T), I.card ≤ k → q.moment I = (m/Real.sqrt T)^I.card := by
  obtain ⟨w,hw,he⟩ := hm
  have hw' : ∀ i, w i ∈ Icc (1 : ℝ) (Real.exp ε) := (layerReference_ae_iff T _).1 hw
  apply exists_layer_mask_of_weightedDiscreteHermite hT hkT w hw'
  intro j hj hjk
  let i : Fin k := ⟨j-1,by omega⟩
  have hi : i.val+1 = j := by dsimp [i]; omega
  have h := congrFun he i
  rw [l2MomentVector_eq_weightedDiscreteHermite] at h
  simpa only [hermiteMomentCurve,hi] using h

end Paper

