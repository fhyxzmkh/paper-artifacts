import V8Math.ChargeAverage
import V8Math.TowerAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}
    {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}
    {hist : (I → ℝ) → Fin n → ℝ} {r s R p q : ℝ} {f : ℝ → ℝ} {C : (Fin n → ℝ) → ℝ}

def batchDiff (A : (Fin n → ℝ) → Fin n → I → ℝ) (B : (Fin n → ℝ) → K → I → ℝ)
    (i : I) (r R q : ℝ) (C : (Fin n → ℝ) → ℝ) (f : ℝ → ℝ)
    (z : ((Fin n → ℝ) × ℝ) × ℝ) :=
  chargeDiff R q (C z.1.1) (batchMean A i r z.1.1) (batchAmount A i r z.1.1)
    (batchAmount B i r z.1.1) f z.1.2 z.2

theorem latent_mark_int (i : I) (hrs : r^2+s^2=1) (hf : MemLp f 2 standardG) :
    Integrable (fun z => markWeight f (latentCoord i r s z)) (PairReference I) :=
  (latentCoord_law i hrs).integrable_comp_of_integrable (g := markWeight f)
    (hf.integrable_sq.add (integrable_const (priorEnergy f)))

namespace BatchHistory

theorem diff_meas (h : BatchHistory A B hist) (i : I) (r R q : ℝ)
    (mc : Measurable C) (mf : Measurable f) : Measurable (batchDiff A B i r R q C f) := by
  have mm := batchMean_meas h.old_meas i r
  have mt := batchAmount_meas h.old_meas i r
  have ma := batchAmount_meas h.new_meas i r
  exact ((markWeight_meas mf).comp measurable_fst.snd).mul
    ((nextCharge_meas R q (mc.comp measurable_fst.fst)
      ((mm.comp measurable_fst.fst).add measurable_snd)
      ((mt.add ma).comp measurable_fst.fst)).sub (mc.comp measurable_fst.fst))

theorem diff_int (h : BatchHistory A B hist) (i : I) (hrs : r^2+s^2=1)
    (R : ℝ) (hq : 1 ≤ q) (mc : Measurable C) (hc : ∀ x, C (hist x) ∈ Icc (0:ℝ) 1)
    (mf : Measurable f) (hf : MemLp f 2 standardG) :
    Integrable (fun z => batchDiff A B i r R q C f
      ((hist z.1,latentCoord i r s z),gainValue B hist i r z)) (PairReference I) := by
  have hm := (h.diff_meas i r R q mc mf).comp
    (((h.history_meas.comp measurable_fst).prodMk (latentCoord_law i hrs).measurable).prodMk
      (h.gain_meas i r))
  apply (latent_mark_int i hrs hf).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun z => chargeDiff_abs _ _ (zero_le_one.trans hq)
    (add_nonneg (amount_nonneg A i r _) (amount_nonneg B i r _)) (hc _) _ _ _

theorem charge_step (h : BatchHistory A B hist) (i : I) (hrs : r^2+s^2=1) (hr : r^2<1)
    (hp : p ≤ q) (hq : 1 ≤ q) (mc : Measurable C)
    (hc : ∀ x, Ready R p q (C (hist x)) (batchMean A i r (hist x)) (batchAmount A i r (hist x)))
    (mf : Measurable f) (hf : MemLp f 2 standardG) (hR : InRange R f) :
    (∫ z, batchDiff A B i r R q C f ((hist z.1,latentCoord i r s z),gainValue B hist i r z)
        ∂PairReference I) ≤
      153615*R^2*(Real.exp (p/4)/q)*priorEnergy f*
        ∫ x, batchAmount B i r (hist x) ∂gaussianRows I := by
  have hi := h.diff_int i hrs R hq mc (fun x => (hc x).1) mf hf
  obtain ⟨_,hj,he⟩ := (h.posterior_coord i hrs).tower (h.gain_sampler i hrs hr)
    (h.diff_meas i r R q mc mf) hi
  have ha := amount_integrable h.new_meas h.history_meas h.current i hr.le
  rw [he]
  refine (integral_mono hj ((ha.comp_fst (gaussianRows I)).const_mul
    (153615*R^2*(Real.exp (p/4)/q)*priorEnergy f)) (fun z => ?_)).trans_eq ?_
  · have hd : 0 ≤ batchAmount B i r (hist z.1)-batchAmount B i r (hist z.1)^2 /
        (1-batchAmount A i r (hist z.1)) := (h.gain_variance i hrs hr (hist z.1)).1
    have hx := chargeAverage_step (hc z.1) hp hq (amount_nonneg B i r (hist z.1)) hd mf hf hR
    simpa only [chargeAverage,batchDiff,normalDraw,postSample,gainDraw,gainDrift,
      regressMean,regressVar,batchRemain,batchAmount] using hx
  · rw [integral_const_mul,integral_fun_fst (fun x => batchAmount B i r (hist x)),
      probReal_univ,one_smul]

end BatchHistory

end
end V8.RealModel
