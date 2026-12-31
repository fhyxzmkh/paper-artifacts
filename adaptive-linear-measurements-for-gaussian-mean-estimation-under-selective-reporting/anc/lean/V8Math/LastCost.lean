import V8Math.LastPosterior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ}
    {r s : ℝ} {n l : ℕ}

namespace BatchPath

theorem meanCredit_bound (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2 < 1) (l : ℕ) :
    Integrable (d.meanCredit r l) (gaussianRows I) ∧
    (∫ x, d.meanCredit r l x ∂gaussianRows I) ≤ 2*n := by
  have hi : Integrable (fun x => ∑ i, d.mean i r l x^2) (gaussianRows I) :=
    integrable_finsetSum _ fun i _ => ((d.before l).mean_lp i r).integrable_sq
  have hj := integrable_finsetSum Finset.univ fun i _ => d.spent_int i hr l
  refine ⟨hi.add hj,?_⟩
  unfold meanCredit
  rw [integral_add hi hj]
  unfold mean spent
  obtain ⟨he,ha⟩ := (d.before l).mean_budget hrs
  linarith only [he,ha]

theorem last_cost (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2<1) (hl : 0 < l)
    (h : RangeFamily R H) :
    (∫ z, d.lastCost r l R H (d.hist l z.1,latentAll r s z) ∂PairReference I) ≤
      40*rangeBudget l R H*n := by
  obtain ⟨_,hi,he⟩ := (d.last_sampler l r s).average (d.lastCost_meas r l h)
    (d.lastCost_int hrs l h)
  obtain ⟨hj,hb⟩ := d.meanCredit_bound hrs hr l
  let J := rangeBudget l R H
  have hm : Integrable (fun z => 16*J*n+12*J*d.meanCredit r l z.1) (PairReference I) :=
    (integrable_const _).add ((hj.comp_fst _).const_mul _)
  rw [he]
  refine (integral_mono hi hm (fun z => d.last_draw_cost hrs hr hl h z.1)).trans ?_
  rw [integral_add (integrable_const _) ((hj.comp_fst _).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_fun_fst (d.meanCredit r l),
    probReal_univ,one_smul]
  unfold J
  linarith only [mul_le_mul_of_nonneg_left hb (h.budget_nonneg l)]

def fullMarks (d : BatchPath I n) (i : I) (r R : ℝ) (l : ℕ) : Set (I → ℝ) :=
  {x | d.meter i r R l l x = 1}

theorem fullMarks_meas (d : BatchPath I n) (i : I) (r R : ℝ) (l : ℕ) :
    MeasurableSet (d.fullMarks i r R l) :=
  measurableSet_eq_fun (d.meter_meas i r R l l) measurable_const

def markedTerm (d : BatchPath I n) (r s : ℝ) (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ)
    (k : K) (i : I) (z : DoubleRow I) :=
  (Prod.fst ⁻¹' d.fullMarks i r (R k) l).indicator
    (fun y => markWeight (H k) (latentCoord i r s y)) z

omit [Fintype K] in
theorem markedTerm_int (d : BatchPath I n) (hrs : r^2+s^2=1) (l : ℕ)
    (h : RangeFamily R H) (k : K) (i : I) :
    Integrable (d.markedTerm r s l R H k i) (PairReference I) :=
  (latent_mark_int i hrs (h.lp k)).indicator (measurable_fst (d.fullMarks_meas i r _ l))

theorem all_marked_cost (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2<1) (l : ℕ)
    (h : RangeFamily R H) :
    (∫ z, ∑ k, ∑ i, d.markedTerm r s l R H k i z ∂PairReference I) ≤
      307230*rangeBudget l R H*n := by
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun i _ =>
    d.markedTerm_int hrs l h k i),rangeBudget,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact d.covered_cost hrs hr (h.large k) l (h.meas k) (h.lp k) (h.support k)
    (fun i => d.fullMarks i r (R k) l) (fun i => d.fullMarks_meas i r _ l)
    (fun _ _ hmem => hmem)

end BatchPath

end
end V8.RealModel
