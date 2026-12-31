import V8Math.LiveRanges

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ}
    {r s : ℝ} {n l : ℕ}

namespace BatchPath

def lastDraw (d : BatchPath I n) (l : ℕ) (r s : ℝ) (p : (Fin n → ℝ) × (I ⊕ I → ℝ)) :=
  fun i => batchMean (d.rows l) i r p.1 + rowRead (postRow (d.rows l p.1) i r s) p.2

theorem last_sampler (d : BatchPath I n) (l : ℕ) (r s : ℝ) :
    ConditionalSampler (PairReference I) (fun p => d.hist l p.1) (latentAll r s)
      (gaussianRows (I ⊕ I)) (d.lastDraw l r s) := by
  have h := d.before l
  have h₁ := adaptive_sampler h.old_meas h.old h.causal h.record
  have h₂ := (h₁.indep (gaussianRows I)).reparam (splitVector_law I)
  have h₃ := h₂.transform (f := fun p => latentAll r s p.2) ((latentAll_meas r s).comp measurable_snd)
  unfold latentAll at h₃
  simp only [id_eq,postRow_read] at h₃
  exact h₃

def coordinateTest (d : BatchPath I n) (r : ℝ) (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ)
    (x : I → ℝ) (i : I) :=
  remainingPart H (d.live i r l R (d.hist l x)) (d.mean i r l x) (d.spent i r l x)

theorem retain_axis (d : BatchPath I n) (hrs : r^2+s^2=1) (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ)
    (x : I → ℝ) (z : I ⊕ I → ℝ) :
    d.retained r l R H (d.hist l x,d.lastDraw l r s (d.hist l x,z)) =
    axisTransform (postAxis (d.rows l (d.hist l x)) r s) (d.coordinateTest r l R H x) z := by
  funext i
  dsimp only [retained,lastDraw]
  rw [postAxis_read ((d.before l).old _) hrs]
  rfl

def meanCredit (d : BatchPath I n) (r : ℝ) (l : ℕ) (x : I → ℝ) :=
  (∑ i, d.mean i r l x ^ 2) + (∑ i, d.spent i r l x)

theorem last_mean (d : BatchPath I n) (hr : r^2<1) (hl : 0 < l)
    (h : RangeFamily R H) (x : I → ℝ) :
    vectorEnergy (axisMean (d.coordinateTest r l R H x)) ≤
      6*rangeBudget l R H * d.meanCredit r l x := by
  rw [vectorEnergy_eq,meanCredit,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl' := d.live_at i r l h x
  have ha : d.spent i r l x ≤ 1 := amount_le_one (d.before l).old i hr.le _
  have hb : 0 ≤ d.spent i r l x := amount_nonneg _ _ _ _
  have hh := h.remaining_mean hl hl'
  refine hh.trans ?_
  rw [← mul_assoc,mul_comm (rangeBudget l R H) 6]
  exact mul_le_mul_of_nonneg_left (by nlinarith)
    (mul_nonneg (by norm_num) (h.budget_nonneg _))

theorem last_draw_cost (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2<1) (hl : 0 < l)
    (h : RangeFamily R H) (x : I → ℝ) :
    (∫ z, d.lastCost r l R H (d.hist l x,d.lastDraw l r s (d.hist l x,z))
      ∂gaussianRows (I ⊕ I)) ≤
    16*rangeBudget l R H*n+12*rangeBudget l R H*d.meanCredit r l x := by
  let A := d.rows l (d.hist l x)
  have ho : OrthoBlock A := (d.before l).old _
  have hh := postAxis_gram ho hrs
  have hg (i : I) : MemLp (d.coordinateTest r l R H x i) 2 standardG :=
    h.remaining_lp hl (d.live_at i r l h x)
  have hk (i : I) :
      (1-r^2*leverage A i)⁻¹*(∫ z, centerAtG (d.coordinateTest r l R H x i) z^2 ∂standardG) ≤
      8*rangeBudget l R H := h.remaining_variance hl (d.live_at i r l h x)
  have ht := hh.projection (postAxis_unit ho hrs hr) hg
    (mul_nonneg (by norm_num) (h.budget_nonneg _)) hk (d.finalRows l (d.hist l x))
  simp only [lastCost,d.retain_axis hrs]
  exact ht.trans (by linarith only [d.last_mean hr hl h x])

end BatchPath

end
end V8.RealModel
