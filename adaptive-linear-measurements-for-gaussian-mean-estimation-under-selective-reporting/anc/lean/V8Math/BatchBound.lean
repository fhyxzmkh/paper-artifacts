import V8Math.StagePath

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 210000
namespace V8.RealModel
noncomputable section

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {v : NNReal}
    {ρ s τ r b : ℝ} {g : ℝ → ℝ}

def weightedSquare (l : ℕ) (g : ℝ → ℝ) (w : ℝ) := g w^2 * roundWeight l (2+|w|)

theorem weightedSquare_meas (l : ℕ) (mg : Measurable g) : Measurable (weightedSquare l g) :=
  (mg.pow_const 2).mul ((roundWeight_meas l).comp
    (show Measurable (fun w : ℝ => 2+|w|) by fun_prop))

theorem weightedSquare_ge (l : ℕ) (g : ℝ → ℝ) (w : ℝ) : g w^2 ≤ weightedSquare l g w :=
  le_mul_of_one_le_right (sq_nonneg _) (roundWeight_one l (by linarith [abs_nonneg w]))

theorem weightedSquare_nonneg (l : ℕ) (g : ℝ → ℝ) (w : ℝ) : 0 ≤ weightedSquare l g w :=
  (sq_nonneg _).trans (weightedSquare_ge _ _ _)

theorem weightedSquare_lp {P : Measure ℝ} (mg : Measurable g)
    (hi : Integrable (weightedSquare l g) P) : MemLp g 2 P := by
  apply (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr
  exact hi.mono' (mg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w =>
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (weightedSquare_ge _ _ _))

namespace LinearPolicy

/-- l+1 batches, m total slots. For each fixed seed, the cumulative array
    at every boundary is determined by previous answers. Only the realized
    rows must agree, even for zero, redundant or unused slots. -/
def InBatches (d : LinearPolicy I n S) (l : ℕ) :=
  ∀ a, ∃ D : StageRule I n, ∀ x, D.path (l+1) x = d.realized (a,x)

theorem InBatches.fixed {d : LinearPolicy I n S} (h : d.InBatches 0) :
    ∀ a x, d.realized (a,x) = d.realized (a,0) := by
  intro a x
  obtain ⟨D,hD⟩ := h a
  rw [← hD,← hD]
  exact D.prior 0 _ _ (by intro i;simp [D.zero,rowRead])

theorem InBatches.reference_bound {d : LinearPolicy I n S} (hd : d.InBatches l) (a : S)
    (μ τ : ℝ) (hrs : r^2+b^2=1) (hr : r^2 < 1) (hl : 0 < l)
    (hv : 1/2 ≤ (v:ℝ)) (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0)
    (hi : Integrable (weightedSquare l g) (gaussianReal 0 v)) :
    (∫ p, referenceEnergy (d.referenceRows a μ τ) v r b g p ∂PairReference I) ≤
      1229000*(∫ w, weightedSquare l g w ∂gaussianReal 0 v)*n := by
  obtain ⟨D,hD⟩ := hd a
  have he : d.referenceRows a μ τ = (D.shifted (fun _ => μ) τ).path (l+1) := by
    funext x
    exact (hD (referenceData μ τ x)).symm
  have hm := standardizedShift_meas v mg
  have hf : MemLp (standardizedShift v g) 2 standardG :=
    (weightedSquare_lp mg hi).comp_measurePreserving (standard_scale v)
  have hc : (∫ x, standardizedShift v g x ∂standardG) = 0 :=
    (preserved_integral (standard_scale v) mg).symm.trans hz
  have hj : Integrable (rangePenalty v l (standardizedShift v g)) standardG :=
    (standard_scale v).integrable_comp_of_integrable hi
  rw [he,preserved_integral (standard_scale v) (weightedSquare_meas l mg)]
  have hb := (D.shifted (fun _ => μ) τ).weighted_energy hrs hr hl hv hm hf hc hj
  simpa only [referenceEnergy,rangePenalty,weightedSquare,Function.comp_def,
    standardizedShift,latentVector,latentAll] using hb

theorem InBatches.many_cost {d : LinearPolicy I n S} (hd : d.InBatches l)
    (P : Measure S) [IsProbabilityMeasure P] (μ ρ : ℝ) (hs : 0 < s) (hl : 0 < l)
    (hv : 1/2 ≤ (v:ℝ)) (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0)
    (hi : Integrable (weightedSquare l g) (gaussianReal 0 v)) :
    d.smoothCost P (gaussianReal 0 v) μ ρ s g ≤
      1229000*(∫ w, weightedSquare l g w ∂gaussianReal 0 v)*n := by
  have ha := referenceAxes v ρ hs
  obtain ⟨hj,he⟩ := d.standard_cost P μ ha mg (weightedSquare_lp mg hi)
  rw [he]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hj (integrable_const _) (fun a =>
      hd.reference_bound a μ (refScale v ρ s) ha.unit ha.residual hl hv mg hz hi)

end LinearPolicy

end
end V8.RealModel
