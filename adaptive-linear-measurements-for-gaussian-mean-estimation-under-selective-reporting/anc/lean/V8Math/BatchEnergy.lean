import V8Math.RowSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}
    {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}
    {t : (I → ℝ) → Fin n → ℝ} {r s : ℝ}

omit [Fintype I] in
theorem amount_nonneg (B : (Fin n → ℝ) → K → I → ℝ) (i : I) (r : ℝ) (a : Fin n → ℝ) :
    0 ≤ batchAmount B i r a := by unfold batchAmount leverage;positivity

theorem amount_le_one {B : (Fin n → ℝ) → K → I → ℝ} (h : ∀ a, OrthoBlock (B a))
    (i : I) (hr : r^2 ≤ 1) (a : Fin n → ℝ) : batchAmount B i r a ≤ 1 :=
  (mul_le_of_le_one_right (sq_nonneg _) ((h a).leverage_bound i)).trans hr

theorem amount_integrable (mb : Measurable B) (mt : Measurable t)
    (h : ∀ a, OrthoBlock (B a)) (i : I) (hr : r^2 ≤ 1) :
    Integrable (fun x => batchAmount B i r (t x)) (gaussianRows I) := by
  apply Integrable.of_bound ((batchAmount_meas mb i r).comp mt).aestronglyMeasurable 1
  apply ae_of_all
  intro x
  rw [Function.comp_apply,Real.norm_of_nonneg (amount_nonneg _ _ _ _)]
  exact amount_le_one h i hr _

theorem amount_budget (h : ∀ a, OrthoBlock (B a)) (hr : r^2 ≤ 1) (a : Fin n → ℝ) :
    (∑ i, batchAmount B i r a) ≤ Fintype.card K := by
  simp only [batchAmount,← Finset.mul_sum]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hr).trans (h a).trace_bound

namespace BatchHistory

omit [Fintype K] in
theorem mean_lp (h : BatchHistory A B t) (i : I) (r : ℝ) :
    MemLp (fun x => batchMean A i r (t x)) 2 (gaussianRows I) := by
  have he (x) : batchMean A i r (t x) = batchGain A i r (t x) x := by
    have hr : observeRows (A (t x)) x = t x := congrFun h.record x
    rw [batchMean,batchGain,spanPart,hr]
  simp_rw [he]
  exact batchGain_lp h.old_meas h.history_meas h.old i r

theorem mean_energy (h : BatchHistory A B t) (i : I) (hrs : r^2+s^2=1) :
    (∫ x, batchMean A i r (t x)^2 ∂gaussianRows I) =
      ∫ x, batchAmount A i r (t x) ∂gaussianRows I := by
  have hr : r^2 ≤ 1 := by linarith only [hrs,sq_nonneg s]
  have hp := h.posterior_coord i hrs
  have hi := latentCoord_law i hrs
  have hw (a : Fin n → ℝ) : 0 ≤ batchRemain A i r a :=
    sub_nonneg.mpr (amount_le_one h.old i hr _)
  have hl := hp.normal_second (standardG_memLp.comp_measurePreserving hi) hw
  have he := (integral_congr_ae hl.2).trans (integral_condExp hp.observed.comap_le)
  have hx : (∫ p, latentCoord i r s p ^ 2 ∂PairReference I) = 1 :=
    (preserved_integral hi (f := fun z => z^2) (by fun_prop)).symm.trans standardG_second
  change (∫ p, batchRemain A i r (t p.1)+batchMean A i r (t p.1)^2 ∂PairReference I) =
    ∫ p, latentCoord i r s p ^ 2 ∂PairReference I at he
  rw [hx,integral_fun_fst (fun x => batchRemain A i r (t x)+batchMean A i r (t x)^2),
    probReal_univ,one_smul] at he
  have ha := amount_integrable h.old_meas h.history_meas h.old i hr
  have hb : Integrable (fun x => batchRemain A i r (t x)) (gaussianRows I) :=
    (integrable_const 1).sub ha
  have hj : (∫ x, batchRemain A i r (t x) ∂gaussianRows I) =
      1-(∫ x, batchAmount A i r (t x) ∂gaussianRows I) := by
    rw [← show (∫ _ : I → ℝ, (1:ℝ) ∂gaussianRows I) = 1 by simp,
      ← integral_sub (integrable_const _) ha]
    rfl
  rw [integral_add hb (h.mean_lp i r).integrable_sq,hj] at he
  linarith only [he]

theorem mean_budget (h : BatchHistory A B t) (hrs : r^2+s^2=1) :
    (∫ x, ∑ i, batchMean A i r (t x)^2 ∂gaussianRows I) =
      (∫ x, ∑ i, batchAmount A i r (t x) ∂gaussianRows I) ∧
    (∫ x, ∑ i, batchAmount A i r (t x) ∂gaussianRows I) ≤ n := by
  have hr : r^2 ≤ 1 := by linarith only [hrs,sq_nonneg s]
  have hi (i : I) (_ : i ∈ Finset.univ) := amount_integrable h.old_meas h.history_meas h.old i hr
  constructor
  · rw [integral_finsetSum _ (fun i _ => (h.mean_lp i r).integrable_sq),integral_finsetSum _ hi]
    exact Finset.sum_congr rfl (fun i _ => h.mean_energy i hrs)
  · have he := integral_mono (integrable_finsetSum _ hi)
      (integrable_const (Fintype.card (Fin n):ℝ)) (fun x => amount_budget h.old hr (t x))
    simpa only [Fintype.card_fin,integral_const,probReal_univ,one_smul] using he

end BatchHistory

end
end V8.RealModel
