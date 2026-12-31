import V8Math.BatchBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 230000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {v : NNReal}
    {ρ s τ r b : ℝ} {g : ℝ → ℝ}


theorem roundWeight_fixed {w : ℝ} (hw : 1 ≤ w) : roundWeight 0 w = 1 := by
  rw [roundWeight,depthAt,div_self (by nlinarith)]

theorem weightedSquare_fixed (g : ℝ → ℝ) : weightedSquare 0 g = fun x => g x^2 := by
  funext w
  rw [weightedSquare,roundWeight_fixed (by linarith [abs_nonneg w] : 1 ≤ 2+|w|),mul_one]

namespace LinearPolicy

theorem InBatches.fixed_cost {d : LinearPolicy I n S} (hd : d.InBatches 0)
    (P : Measure S) [IsProbabilityMeasure P] (μ ρ : ℝ) (hs : 0 < s)
    (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0)
    (hg : MemLp g 2 (gaussianReal 0 v)) :
    d.smoothCost P (gaussianReal 0 v) μ ρ s g ≤
      n * ∫ w, g w^2 ∂gaussianReal 0 v := by
  have ha := referenceAxes v ρ hs
  obtain ⟨hj,he⟩ := d.standard_cost P μ ha mg hg
  rw [he]
  refine (integral_mono hj (integrable_const (n * ∫ w, g w^2 ∂gaussianReal 0 v))
    (fun a => ?_)).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  let A := d.realized (a,0)
  have hm : Measurable (fun x : I → ℝ => vectorEnergy (pathProjection A (g ∘ x))) :=
    vectorEnergy_meas.comp (pathProjection_meas.comp
      (measurable_const.prodMk (coord_map mg (gaussianReal 0 v) I).measurable))
  have h := fixed_projection A mg hg hz
  rw [preserved_integral (latentVector_law I v ha.unit) hm] at h
  have hx : d.referenceRows a μ (refScale v ρ s) = fun _ => A :=
    funext fun x => hd.fixed a (referenceData μ (refScale v ρ s) x)
  rw [hx]
  exact h

theorem InBatches.cost {d : LinearPolicy I n S} (hd : d.InBatches l)
    (P : Measure S) [IsProbabilityMeasure P] (μ ρ : ℝ) (hs : 0 < s)
    (hv : 1/2 ≤ (v:ℝ)) (mg : Measurable g) (hz : (∫ w, g w ∂gaussianReal 0 v) = 0)
    (hi : Integrable (weightedSquare l g) (gaussianReal 0 v)) :
    d.smoothCost P (gaussianReal 0 v) μ ρ s g ≤
      1229000*(n*(∫ w, weightedSquare l g w ∂gaussianReal 0 v)) := by
  cases l with
  | zero =>
    have h := hd.fixed_cost P μ ρ hs mg hz (weightedSquare_lp mg hi)
    rw [weightedSquare_fixed]
    exact h.trans (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (by norm_num))
  | succ l =>
    exact (hd.many_cost P μ ρ hs (Nat.succ_pos _) hv mg hz hi).trans_eq (by ring)

theorem iidLaw_prob (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] : IsProbabilityMeasure (d.iidLaw P Q) :=
  (Measure.isProbabilityMeasure_map_iff d.transcript_meas.aemeasurable).mpr inferInstance

theorem iidLaw_empty (d : LinearPolicy I 0 S) (P : Measure S) [IsProbabilityMeasure P]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    d.iidLaw P Q = P.map (fun a => (a,(0 : Fin 0 → ℝ))) := by
  have he : d.transcript = (fun a => (a,(0 : Fin 0 → ℝ))) ∘ Prod.fst := by
    funext z
    exact Prod.ext rfl (funext fun i => Fin.elim0 i)
  rw [iidLaw,he,← map_before_preserving measurePreserving_fst
    (measurable_id'.prodMk measurable_const)]

end LinearPolicy

end
end V8.RealModel
