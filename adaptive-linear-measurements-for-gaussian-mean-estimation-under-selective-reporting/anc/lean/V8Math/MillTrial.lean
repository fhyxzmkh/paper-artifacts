import V8Math.MillBlock

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {h : ℝ → ℝ}

theorem millLoss_int (hh : BandShape h) (k : ℕ) (z : ℝ) :
    Integrable (millLoss k z) (gainReserveLaw k 0 0.012 h) := by
  let _ := hh.prob mill_band
  have hm : Measurable (millLoss k z) := by
    have ht : Measurable (fun x : GainReserve k 0 => (z,x)) := measurable_const.prodMk measurable_id'
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using! (millLoss_meas k).comp ht
  apply Integrable.of_bound hm.aestronglyMeasurable (4/millUnit^2)
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (millLoss_range k z x).1];exact (millLoss_range k z x).2

theorem millLoss_le (hh : BandShape h) (k : ℕ) (z : ℝ) :
    (∫ x, millLoss k z x ∂gainReserveLaw k 0 0.012 h) ≤
      (z+millBudget k*millA h z)^2+millBudget k*millB2 h z :=
  (integral_mono (millLoss_int hh k z) (millOutcome_lp hh z).integrable_sq
    (fun _ => min_le_left _ _)).trans (millOutcome_cost hh k z)

theorem millLoss_clip (hh : BandShape h) (k : ℕ) (z : ℝ) :
    (∫ x, millLoss k z x ∂gainReserveLaw k 0 0.012 h) ≤ 4/millUnit^2 := by
  let _ := hh.prob mill_band
  have ht := integral_mono (millLoss_int hh k z) (integrable_const _)
    (fun x => (millLoss_range k z x).2)
  rwa [integral_const,probReal_univ,one_smul] at ht

theorem millTrial_reflect (n k : ℕ) (x : GainInputs n k 0) :
    millTrial n k (-x) = millTrial n k x := by
  simp only [millTrial,millLoss,millOutcome,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,pilotZ_neg,
    mul_neg,millAt_reflect,Finset.sum_neg_distrib,← neg_add,neg_sq]

theorem millTrial_law (hh : BandShape h) (n k : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (GainInputs n k 0)) (gainInputLaw n k 0 0.012 h)
      (gainInputLaw n k 0 0.012 (reflectShape h)) := by
  let _ := hh.prob mill_band
  let _ := hh.reflect.prob mill_band
  have hm (m : ℕ) : MeasurePreserving (MeasurableEquiv.neg (Fin m → ℝ))
      (pilotLaw m 0.012 h) (pilotLaw m 0.012 (reflectShape h)) :=
    measurePreserving_pi (fun _ : Fin m => shapeLaw 0.012 h)
      (fun _ => shapeLaw 0.012 (reflectShape h)) (f := fun _ => MeasurableEquiv.neg ℝ)
      (fun _ => shapeLaw_reflect hh mill_band)
  have hl := shapeLaw_reflect hh mill_band
  have ht : MeasurePreserving (MeasurableEquiv.neg Group3) (gainLaw 0.012 h)
      (gainLaw 0.012 (reflectShape h)) := hl.prod (hl.prod hl)
  have hu : MeasurePreserving (MeasurableEquiv.neg (Fin k → Group3))
      (copies (gainLaw 0.012 h) k) (copies (gainLaw 0.012 (reflectShape h)) k) :=
    measurePreserving_pi (fun _ : Fin k => gainLaw 0.012 h)
      (fun _ => gainLaw 0.012 (reflectShape h)) (f := fun _ => MeasurableEquiv.neg Group3)
      (fun _ => ht)
  exact (hm n).prod (hu.prod (hm 0))

theorem millTrial_symmetry (hh : BandShape h) (n k : ℕ) :
    (∫ x, millTrial n k x ∂gainInputLaw n k 0 0.012 h) =
      ∫ x, millTrial n k x ∂gainInputLaw n k 0 0.012 (reflectShape h) := by
  have he := (millTrial_law hh n k).integral_comp' (millTrial n k)
  change (∫ x, millTrial n k (-x) ∂gainInputLaw n k 0 0.012 h) = _ at he
  simpa only [millTrial_reflect] using he

end
end V8.RealModel
