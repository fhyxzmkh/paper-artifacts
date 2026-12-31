import V8Math.BatchMoment
import V8Math.BatchSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}
    {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}
    {t : (I → ℝ) → Fin n → ℝ} {r s : ℝ}

namespace BatchHistory

theorem gain_lp (h : BatchHistory A B t) (i : I) (r : ℝ) :
    MemLp (gainValue B t i r) 2 (PairReference I) :=
  (batchGain_lp h.new_meas h.history_meas h.current i r).comp_measurePreserving
    measurePreserving_fst

theorem gain_variance (h : BatchHistory A B t) (i : I) (hrs : r^2+s^2=1) (hr : r^2<1)
    (a : Fin n → ℝ) :
    0 ≤ batchAmount B i r a - batchAmount B i r a ^ 2 / batchRemain A i r a ∧
    batchAmount B i r a - batchAmount B i r a ^ 2 / batchRemain A i r a ≤ batchAmount B i r a := by
  have hp : 0 < batchRemain A i r a := postRow_positive (h.old a) i hr
  exact ⟨innovation_variance hp (postRow_norm (h.old a) i hrs) (gainRow_norm (h.current a) i r)
    (gainRow_cross (h.perp a) i r s),sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)⟩

/-- Equation (batchreg), conditional on the answers before the new block
    and the latent coordinate. The second view is the centered second moment. -/
theorem batch_regression (h : BatchHistory A B t) (i : I) (hrs : r^2+s^2=1) (hr : r^2<1) :
    let past := fun p => (t p.1,latentCoord i r s p)
    let c := fun p : (Fin n → ℝ) × ℝ =>
      batchAmount B i r p.1 * (p.2-batchMean A i r p.1) / batchRemain A i r p.1
    let w := fun p : (Fin n → ℝ) × ℝ =>
      batchAmount B i r p.1 - batchAmount B i r p.1 ^ 2 / batchRemain A i r p.1
    ConditionalView past (PairReference I) (gainValue B t i r) c ∧
    ConditionalView past (PairReference I) (fun p => (gainValue B t i r p-c (past p))^2) w ∧
    ConditionalView past (PairReference I) (fun p => gainValue B t i r p^2)
      (fun a => w a+c a^2) := by
  have hv := h.gain_sampler i hrs hr
  have hi := h.gain_lp i r
  have hw (p : (Fin n → ℝ) × ℝ) :
      0 ≤ regressVar (batchRemain A i r) (batchAmount B i r) p :=
    (h.gain_variance i hrs hr p.1).1
  exact ⟨hv.normal_mean (hi.integrable (by norm_num)),hv.normal_variance hi hw,
    hv.normal_second hi hw⟩

end BatchHistory

end
end V8.RealModel
