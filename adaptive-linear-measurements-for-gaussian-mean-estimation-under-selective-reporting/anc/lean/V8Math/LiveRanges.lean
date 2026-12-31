import V8Math.RangePosterior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ}
    {r s : ℝ} {n l : ℕ}

omit [Fintype K] in
theorem RangeFamily.center_sum (h : RangeFamily R H) (S : Finset K) (u : ℝ) :
    centerAtG (rangePart H S) u = ∑ k ∈ S, centerAtG (H k) u := by
  simp only [centerAtG,rangePart,Finset.sum_sub_distrib]
  rw [integral_finsetSum _ (fun k _ => (h.lp k).integrable (by norm_num))]

def latentAll (r s : ℝ) (p : DoubleRow I) := fun i => latentCoord i r s p

omit [Fintype I] in
theorem latentAll_meas (r s : ℝ) : Measurable (latentAll (I := I) r s) := by
  unfold latentAll latentCoord;fun_prop

namespace BatchPath

def live (d : BatchPath I n) (i : I) (r : ℝ) (l : ℕ) (R : K → ℝ) (a : Fin n → ℝ) :=
  Finset.univ.filter (fun k => d.charge i r (R k) l l a < 1)

def retained (d : BatchPath I n) (r : ℝ) (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ)
    (p : (Fin n → ℝ) × (I → ℝ)) :=
  fun i => centerAtG (rangePart H (d.live i r l R p.1)) (p.2 i)

def finalRows (d : BatchPath I n) (l : ℕ) (a : Fin n → ℝ) := d.rows l a + d.fresh l a

theorem finalRows_meas (d : BatchPath I n) (l : ℕ) : Measurable (d.finalRows l) :=
  (d.before l).old_meas.add (d.before l).new_meas

theorem finalRows_eq (d : BatchPath I n) (l : ℕ) (x : I → ℝ) :
    d.finalRows l (d.hist l x) = d.rows (l+1) (d.hist (l+1) x) :=
  (funext (d.step l x)).symm

theorem retained_meas (d : BatchPath I n) (r : ℝ) (l : ℕ) (h : RangeFamily R H) :
    Measurable (d.retained r l R H) := by
  apply Measurable.of_eval
  intro i
  simp only [retained,h.center_sum,live,Finset.sum_filter]
  apply Finset.measurable_sum
  intro k _
  have mc := (d.charge_meas i r (R k) l l).comp
    (measurable_fst : Measurable (Prod.fst : (Fin n → ℝ) × (I → ℝ) → _))
  exact Measurable.ite (measurableSet_lt mc measurable_const)
    (((h.meas k).comp ((measurable_pi_apply i).comp measurable_snd)).sub_const _) measurable_const

theorem live_at (d : BatchPath I n) (i : I) (r : ℝ) (l : ℕ) (h : RangeFamily R H)
    (x : I → ℝ) : LiveAt R l (d.live i r l R (d.hist l x)) (d.mean i r l x) (d.spent i r l x) := by
  intro k hk
  exact d.survive_last i r (h.large k) x (Finset.mem_filter.mp hk).2

def lastCost (d : BatchPath I n) (r : ℝ) (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ)
    (p : (Fin n → ℝ) × (I → ℝ)) :=
  vectorEnergy (pathProjection (d.finalRows l p.1) (d.retained r l R H p))

theorem lastCost_meas (d : BatchPath I n) (r : ℝ) (l : ℕ) (h : RangeFamily R H) :
    Measurable (d.lastCost r l R H) :=
  vectorEnergy_meas.comp (pathProjection_meas.comp
    (((d.finalRows_meas l).comp measurable_fst).prodMk (d.retained_meas r l h)))

theorem lastCost_int (d : BatchPath I n) (hrs : r^2+s^2=1) (l : ℕ) (h : RangeFamily R H) :
    Integrable (fun z => d.lastCost r l R H (d.hist l z.1,latentAll r s z)) (PairReference I) := by
  have hi : Integrable (fun z => ∑ i, 2*∑ k, markWeight (H k) (latentCoord i r s z))
      (PairReference I) := integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun k _ => latent_mark_int i hrs (h.lp k)).const_mul _
  apply hi.mono' ((d.lastCost_meas r l h).comp
    (((d.before l).history_meas.comp measurable_fst).prodMk (latentAll_meas r s))).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  simp only [Function.comp_apply,lastCost,Real.norm_of_nonneg (vectorEnergy_nonneg _)]
  refine (pathProjection_contract _ _).trans ?_
  rw [vectorEnergy_eq]
  exact Finset.sum_le_sum fun i _ => (h.marked_square _ _).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => markWeight_nonneg _ _)) (by norm_num))

end BatchPath

end
end V8.RealModel
