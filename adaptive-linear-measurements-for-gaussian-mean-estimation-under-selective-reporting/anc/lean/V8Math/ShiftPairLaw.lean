import V8Math.RawPairDensity
import V8Math.PilotCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def addEquivReal (a : ℝ) : ℝ ≃ᵐ ℝ where
  toFun x := x+a
  invFun x := x-a
  left_inv := fun x => add_sub_cancel_right x a
  right_inv := fun x => sub_add_cancel x a
  measurable_toFun := measurable_id'.add_const _
  measurable_invFun := measurable_id'.sub_const _

theorem ProjectedDensity.translateReal {P : Measure ℝ} {w : ℝ → ℝ}
    (hp : ProjectedDensity id P standardG w) (a : ℝ) :
    ProjectedDensity (fun x => x+a) P standardG (tiltTranslate a w) := by
  have h : MeasurePreserving (addEquivReal a) standardG (gaussianReal a 1) := by
    refine ⟨(addEquivReal a).measurable,?_⟩
    change standardG.map (fun x => x+a) = _
    rw [standardG,gaussianReal_map_add_const,zero_add]
  have ht := projectedDensity_transfer measurable_id hp (addEquivReal a) h
  have mw : Measurable (fun x => w (x-a)) := hp.1.comp (measurable_id'.sub_const a)
  refine ⟨(shiftLikelihood_meas a).mul mw,fun _ => mul_nonneg (Real.exp_pos _).le (hp.2.1 _),?_⟩
  have he : P.map (fun x => x+a) =
      (gaussianReal a 1).withDensity (fun y => ENNReal.ofReal (w (y-a))) := ht.2.2
  rw [he,gaussian_shift_density,
    ← withDensity_mul _ (shiftLikelihood_meas a).ennreal_ofReal mw.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun x =>
    (ENNReal.ofReal_mul (show 0 ≤ shiftLikelihood a x from (Real.exp_pos _).le) (q := w (x-a))).symm)

def translateTriple (b : ℝ) (p : Group3) := (p.1+b,p.2.1+b,p.2.2+b)

theorem translateTriple_meas (b : ℝ) : Measurable (translateTriple b) := by
  unfold translateTriple;fun_prop

theorem ProjectedDensity.translateTriple {P : Measure ℝ} [IsProbabilityMeasure P] {w : ℝ → ℝ}
    (hp : ProjectedDensity id P standardG w) (b : ℝ) :
    ProjectedDensity (V8.RealModel.translateTriple b) (groupLaw P P P) groupG
      (tripleOuter (tiltTranslate b w) (tiltTranslate b w) (tiltTranslate b w)) := by
  have h := hp.translateReal b
  have m := measurable_id'.add_const b
  exact h.prod (h.prod h m m) m (m.prodMap m)

def upperShift (ε z : ℝ) := -(pairC*z*ε)
def fullWeight (w : ℝ → ℝ) := tripleOuter w w w

theorem upperShift_eq (ε z : ℝ) : upperShift ε z = -(√2*(capBiasUnit*ε*z)) := by
  have he : 2*halfUnit = √2*capBiasUnit := by
    simpa only [pairOffset,one_mul] using pairOffset_eq (1:ℝ)
  unfold upperShift pairC
  rw [he]
  ring

theorem actualMoment_integral {ε : ℝ} {h w : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1)
    (hw : ProjectedDensity id (rawPairLaw (shapeLaw ε h)) standardG w) (z : ℝ) (k : ℕ) :
    actualMoment ε h (capBiasUnit*ε*z) k =
      ∫ p, groupT p^k * fullWeight (tiltTranslate (upperShift ε z) w) p ∂groupG := by
  let _ := hh.prob he
  have hv := (hw.translateTriple (upperShift ε z)).expect (translateTriple_meas _)
    (groupT_meas.pow_const k)
  have ht (p : Group3) : groupT (translateTriple (upperShift ε z) p) =
      shiftedGroup (capBiasUnit*ε*z) p := by
    rw [upperShift_eq]
    simp only [translateTriple,shiftedGroup,← sub_eq_add_neg]
  simp only [ht] at hv
  exact hv

theorem actualA_sign {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (z : ℝ) :
    actualA ε signStep z = signA (pairC*z) ε := by
  rw [actualA,actualMoment_integral sign_shape he (sign_pair_density he)]
  simp only [pow_one]
  rfl

theorem actualB_sign {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) (z : ℝ) :
    actualB ε signStep z = signB (pairC*z) ε := by
  rw [actualB,actualMoment_integral sign_shape he (sign_pair_density he)]
  rfl

end
end V8.RealModel
