import V8Math.StaticQuery
import V8Math.BinaryNesting
import V8Math.FreshList

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m r : ℕ} {ε L : ℝ}

theorem read_subset_le (he : 0 ≤ ε) (hr : 0 < r) (hn : m ≤ N)
    {d : (Fin m → ℝ) → ℝ} (md : Measurable d)
    (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ P, InBand μ ε P →
      (∫ x, (clipLocation (d x)-μ)^2 ∂copies P m) ≤ L) :
    subsetMinimax N m r ε ≤ L := by
  let e : Fin m ↪ Fin N := Fin.castLEEmb hn
  have hB (j : Fin m) (i : Fin N) : unitRow (e j) i = 0 ∨ unitRow (e j) i = 1 := by
    by_cases he : e j = i <;> simp [unitRow,he]
  refine static_subset_le he hr (fun j => unitRow (e j)) hB md (fun μ hμ P hp => ?_)
  let _ := hp.1
  have hc : Measurable (fun x => (clipLocation (d x)-μ)^2) :=
    ((measurable_const.max (md.min measurable_const)).sub_const _).pow_const _
  have hu := h μ hμ P hp
  rw [preserved_integral (sublist_law P e) hc] at hu
  simp_rw [rowRead_unit]
  exact hu

theorem clip_loss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} (md : Measurable d) {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hi : Integrable (fun x => (d x-μ)^2) P) :
    (∫ x, (clipLocation (d x)-μ)^2 ∂P) ≤ ∫ x, (d x-μ)^2 ∂P := by
  have hb : UniformBound (fun x => clipLocation (d x)) :=
    ⟨1,zero_le_one,fun _ => abs_le.mpr (clipLocation_mem _)⟩
  have hc : Measurable (fun x => clipLocation (d x)) := measurable_const.max (md.min measurable_const)
  exact integral_mono ((hb.sub (UniformBound.const μ)).sq.integrable
    ((hc.sub_const μ).pow_const 2)) hi (fun _ => clipLocation_sq hμ _)

theorem subset_count (he : 0 ≤ ε) (hr : 0 < r) (hn : m ≤ N) (t : ℝ) :
    subsetMinimax N m r ε ≤ countRisk m ε t := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨d,rfl⟩
  let Y := fun i (x : Fin m → ℝ) => x i
  have mh : Measurable (hits Y t) := measurable_hits (fun i => measurable_pi_apply i) t
  have md : Measurable (fun x => d (hits Y t x)) := (measurable_of_countable d).comp mh
  refine read_subset_le he hr hn md (fun μ hμ P hp => ?_)
  let _ := hp.1
  have hi := test_integrable (copies P m) (Y := Y) (fun i => measurable_pi_apply i)
    t (fun k => (d k-μ)^2)
  exact (clip_loss_le md hμ hi).trans (le_csSup (iidLosses_bounded _ _ _ _) ⟨μ,hμ,P,hp,rfl⟩)

theorem subset_threshold (he : 0 ≤ ε) (hr : 0 < r) (hn : m ≤ N) :
    subsetMinimax N m r ε ≤ thresholdMinimax m ε := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact subset_count he hr hn t

end
end V8.RealModel
