import V8Math.LastCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ}
    {r s : ℝ} {n l : ℕ}

theorem pathProjection_split (A : Fin n → I → ℝ) (x y : I → ℝ) :
    vectorEnergy (pathProjection A x) ≤
    2*vectorEnergy (pathProjection A y)+2*vectorEnergy (x-y) := by
  have he : pathProjection A x-pathProjection A y = pathProjection A (x-y) := by
    unfold pathProjection
    rw [(residualMap_spec A).sub]
    abel
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (pathProjection_contract A (x-y)) (by norm_num)))
  rw [← he,vectorEnergy_eq,vectorEnergy_eq,vectorEnergy_eq,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (pathProjection A x i-2*pathProjection A y i)]

namespace BatchPath

theorem drop_coordinate (d : BatchPath I n) (i : I) (r s : ℝ) (l : ℕ) (h : RangeFamily R H)
    (z : DoubleRow I) :
    (centerAtG (rangePart H Finset.univ) (latentCoord i r s z) -
      d.retained r l R H (d.hist l z.1,latentAll r s z) i)^2 ≤
    2*∑ k, d.markedTerm r s l R H k i z := by
  classical
  let S := d.live i r l R (d.hist l z.1)
  let u := latentCoord i r s z
  have he : centerAtG (rangePart H Finset.univ) u - centerAtG (rangePart H S) u =
      centerAtG (rangePart H Sᶜ) u := by
    simp_rw [h.center_sum]
    exact sub_eq_iff_eq_add.mpr (Finset.sum_compl_add_sum S _).symm
  change (centerAtG (rangePart H Finset.univ) u - centerAtG (rangePart H S) u)^2 ≤ _
  rw [he]
  refine (h.marked_square _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have eq (k) (hk : k ∈ Sᶜ) : markWeight (H k) u = d.markedTerm r s l R H k i z := by
    have ha : ¬ d.meter i r (R k) l l z.1 < 1 :=
      fun hx => Finset.mem_compl.mp hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    have hm := le_antisymm (d.meter_range i r (h.large k) l l z.1).2 (not_lt.mp ha)
    exact (Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' d.fullMarks i r (R k) l from hm)
      (fun y => markWeight (H k) (latentCoord i r s y))).symm
  rw [Finset.sum_congr rfl eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro k _ _
  unfold markedTerm
  exact Set.indicator_nonneg (fun _ _ => markWeight_nonneg _ _) _

def measured (d : BatchPath I n) (l : ℕ) (r s : ℝ) (f : ℝ → ℝ) (z : DoubleRow I) :=
  vectorEnergy (pathProjection (d.rows (l+1) (d.hist (l+1) z.1)) (f ∘ latentAll r s z))

theorem split_energy (d : BatchPath I n) (r s : ℝ) (l : ℕ) (h : RangeFamily R H) (z : DoubleRow I) :
    d.measured l r s (centerAtG (rangePart H Finset.univ)) z ≤
      2*d.lastCost r l R H (d.hist l z.1,latentAll r s z) +
      4*(∑ k, ∑ i, d.markedTerm r s l R H k i z) := by
  unfold measured lastCost
  rw [d.finalRows_eq]
  refine (pathProjection_split _ _ _).trans (add_le_add (le_refl _) ?_)
  rw [vectorEnergy_eq]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.drop_coordinate i r s l h z)
  rw [← Finset.mul_sum,Finset.sum_comm (f := fun i k => d.markedTerm r s l R H k i z)] at hh
  simp only [Pi.sub_apply,Function.comp_apply,latentAll]
  linarith only [hh]

theorem range_energy (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2<1) (hl : 0 < l)
    (h : RangeFamily R H) :
    (∫ z, d.measured l r s (centerAtG (rangePart H Finset.univ)) z ∂PairReference I) ≤
      1229000*rangeBudget l R H*n := by
  have hi := d.lastCost_int hrs l h
  have hj : Integrable (fun z => ∑ k, ∑ i, d.markedTerm r s l R H k i z) (PairReference I) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => d.markedTerm_int hrs l h k i
  have hu : Integrable (fun z => 2*d.lastCost r l R H (d.hist l z.1,latentAll r s z) +
      4*(∑ k, ∑ i, d.markedTerm r s l R H k i z)) (PairReference I) :=
    (hi.const_mul _).add (hj.const_mul _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => vectorEnergy_nonneg _) hu
    (ae_of_all _ (d.split_energy r s l h))).trans ?_
  rw [integral_add (hi.const_mul 2) (hj.const_mul 4),integral_const_mul,integral_const_mul]
  linarith only [d.last_cost hrs hr hl h,d.all_marked_cost hrs hr l h]

end BatchPath

end
end V8.RealModel
