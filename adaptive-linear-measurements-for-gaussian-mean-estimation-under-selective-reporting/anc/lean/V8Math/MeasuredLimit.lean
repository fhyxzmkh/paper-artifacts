import V8Math.SliceLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {r s R : ℝ} {l j : ℕ} {f : ℝ → ℝ}

variable {v : NNReal}
open scoped Topology

theorem pathProjection_cont (A : Fin n → I → ℝ) :
    Continuous (fun x => vectorEnergy (pathProjection A x)) := by
  have hc : Continuous (residualMap A) := by
    apply continuous_pi
    intro i
    simp_rw [(residualMap_spec A).coord]
    unfold rowRead
    fun_prop
  unfold pathProjection vectorEnergy rowRead
  fun_prop

namespace BatchPath

theorem measured_meas (d : BatchPath I n) (l : ℕ) (r s : ℝ)
    (mf : Measurable f) : Measurable (d.measured l r s f) := by
  have hm : Measurable (fun z : DoubleRow I => f ∘ latentAll r s z) :=
    Measurable.of_eval (fun i => mf.comp ((measurable_pi_apply i).comp (latentAll_meas _ _)))
  exact vectorEnergy_meas.comp (pathProjection_meas.comp
    (((d.before (l+1)).causal.meas.comp measurable_fst).prodMk hm))

theorem measured_limit (d : BatchPath I n) (hrs : r^2+s^2=1) (l : ℕ)
    (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hz : (∫ x, f x ∂standardG) = 0) :
    Tendsto (fun N => ∫ z, d.measured l r s (centerAtG (partialShift v f N)) z ∂PairReference I)
      atTop (𝓝 (∫ z, d.measured l r s f z ∂PairReference I)) := by
  have hi : Integrable (fun z => ∑ i, 2*markWeight f (latentCoord i r s z)) (PairReference I) :=
    integrable_finsetSum _ fun i _ => (latent_mark_int i hrs hf).const_mul _
  refine tendsto_integral_of_dominated_convergence _
    (fun N => (d.measured_meas _ _ _ (((slice_family hv mf hf N).part_meas Finset.univ).sub_const _)
      ).aestronglyMeasurable) hi ?_ ?_
  · intro N
    refine ae_of_all _ fun z => ?_
    rw [measured,Real.norm_of_nonneg (vectorEnergy_nonneg _)]
    refine (pathProjection_contract _ _).trans ?_
    rw [vectorEnergy_eq]
    exact Finset.sum_le_sum fun i _ => centered_partial_bound hv mf hf N (latentCoord i r s z)
  · refine ae_of_all _ fun z => ?_
    have he : Tendsto (fun N => centerAtG (partialShift v f N) ∘ latentAll r s z)
        atTop (𝓝 (f ∘ latentAll r s z)) :=
      tendsto_pi_nhds.mpr (fun i => centered_partial_limit hv mf hf hz (latentCoord i r s z))
    exact ((pathProjection_cont (d.rows (l+1) (d.hist (l+1) z.1))).tendsto _).comp he

theorem weighted_energy (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hl : 0 < l) (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hz : (∫ x, f x ∂standardG) = 0) (hi : Integrable (rangePenalty v l f) standardG) :
    (∫ z, d.measured l r s f z ∂PairReference I) ≤
      1229000*(∫ u, rangePenalty v l f u ∂standardG)*n := by
  apply le_of_tendsto' (d.measured_limit hrs l hv mf hf hz)
  intro N
  have h := slice_family hv mf hf N
  refine (d.range_energy hrs hr hl h).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (slice_budget v l f N h hi) (by norm_num)) (by positivity)

end BatchPath

end
end V8.RealModel
