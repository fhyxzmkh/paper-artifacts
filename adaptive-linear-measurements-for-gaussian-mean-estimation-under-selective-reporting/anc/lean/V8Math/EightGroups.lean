import V8Math.CoarseGroup

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace V8.RealModel
noncomputable section

abbrev actualGroup (ε : ℝ) (h : ℝ → ℝ) :=
  groupLaw (rawPairLaw (shapeLaw ε h)) (rawPairLaw (shapeLaw ε h)) (rawPairLaw (shapeLaw ε h))

abbrev eightLaw (ε : ℝ) (h : ℝ → ℝ) := copies (actualGroup ε h) 8

def eightError (ε z : ℝ) (p : Fin 8 → Group3) :=
  z+ε*∑ i, shiftedGroup (capBiasUnit*ε*z) (p i)

def capConditional (ε : ℝ) (h : ℝ → ℝ) (z : ℝ) :=
  z^2+8*ε^2*(2*z*actualA ε h z+actualB ε h z)+56*ε^4*actualA ε h z^2

variable {ε : ℝ} {h : ℝ → ℝ}

theorem shiftedGroup_joint :
    Measurable (fun p : ℝ × Group3 => shiftedGroup p.1 p.2) := by
  unfold shiftedGroup
  apply groupT_meas.comp (f := fun p : ℝ × Group3 =>
    (p.2.1-√2*p.1,p.2.2.1-√2*p.1,p.2.2.2-√2*p.1))
  fun_prop

theorem actualMoment_meas [IsProbabilityMeasure (shapeLaw ε h)] (k : ℕ) :
    Measurable (fun t => actualMoment ε h t k) :=
  ((shiftedGroup_joint.pow_const k).stronglyMeasurable.integral_prod_right'
    (ν := actualGroup ε h)).measurable

theorem actualA_meas [IsProbabilityMeasure (shapeLaw ε h)] : Measurable (actualA ε h) :=
  ((actualMoment_meas 1).comp (measurable_const.mul measurable_id')).div_const _

theorem actualB_meas [IsProbabilityMeasure (shapeLaw ε h)] : Measurable (actualB ε h) :=
  (actualMoment_meas 2).comp (measurable_const.mul measurable_id')

theorem eightError_meas (ε : ℝ) :
    Measurable (fun p : ℝ × (Fin 8 → Group3) => eightError ε p.1 p.2) := by
  have hm (i : Fin 8) : Measurable (fun p : ℝ × (Fin 8 → Group3) =>
      shiftedGroup (capBiasUnit*ε*p.1) (p.2 i)) := by
    let a := fun p : ℝ × (Fin 8 → Group3) => (capBiasUnit*ε*p.1,p.2 i)
    have ma : Measurable a := by unfold a;fun_prop
    have e := shiftedGroup_joint.comp ma
    simpa only [Function.comp_def,a] using e
  have hs := Finset.measurable_sum (Finset.univ : Finset (Fin 8))
    (f := fun i (p : ℝ × (Fin 8 → Group3)) => shiftedGroup (capBiasUnit*ε*p.1) (p.2 i))
    (fun i _ => hm i)
  have ht := measurable_fst.add (hs.const_mul ε)
  simpa only [eightError,Pi.add_def] using ht

theorem actualGroup_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) (t : ℝ) :
    MemLp (shiftedGroup t) 2 (actualGroup ε h) := by
  let _ := hh.prob ⟨he.1,he.2.trans (by norm_num : (0.01:ℝ) ≤ 1)⟩
  have hp : DensityCeiling (rawPairLaw (shapeLaw ε h)) standardG (1.01^2) :=
    (hh.ceiling he).raw (hh.ceiling he)
  exact groupLaw_lp hp hp hp t

theorem eightError_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) (z : ℝ) :
    MemLp (eightError ε z) 2 (eightLaw ε h) := by
  let _ := hh.prob ⟨he.1,he.2.trans (by norm_num : (0.01:ℝ) ≤ 1)⟩
  exact (memLp_const z).add ((copies_sum_lp (actualGroup_lp hh he _) 8).const_mul ε)

theorem cap_conditional (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) (z : ℝ) :
    (∫ p, eightError ε z p^2 ∂eightLaw ε h) = capConditional ε h z := by
  let _ := hh.prob ⟨he.1,he.2.trans (by norm_num : (0.01:ℝ) ≤ 1)⟩
  let t := capBiasUnit*ε*z
  let f := shiftedGroup t
  let S := fun p : Fin 8 → Group3 => ∑ i, f (p i)
  have hf := actualGroup_lp hh he t
  have hs : MemLp S 2 (eightLaw ε h) := copies_sum_lp hf 8
  have hm : (∫ p, S p ∂eightLaw ε h) = 8*(ε*actualA ε h z) := by
    have ha : ε*actualA ε h z = ∫ p, f p ∂actualGroup ε h := by
      rw [actualA,mul_div_cancel₀ _ hp.ne']
      simp only [actualMoment,groupMoment,pow_one]
      rfl
    rw [ha]
    simpa only [Nat.cast_ofNat] using copies_mean (shiftedGroup_meas t) hf 8
  have hq : (∫ p, S p^2 ∂eightLaw ε h) =
      8*actualB ε h z+56*(ε*actualA ε h z)^2 := by
    have ha : ε*actualA ε h z = ∫ p, f p ∂actualGroup ε h := by
      rw [actualA,mul_div_cancel₀ _ hp.ne']
      simp only [actualMoment,groupMoment,pow_one]
      rfl
    rw [ha]
    have hx := copies_second (shiftedGroup_meas t) hf 8
    norm_num at hx
    exact hx
  have eq (p : Fin 8 → Group3) : eightError ε z p = ε*S p- -z := by
    change z+ε*S p = _
    ring
  have hl : MemLp (fun p => ε*S p) 2 (eightLaw ε h) := hs.const_mul _
  simp_rw [eq]
  rw [mean_sq_center hl]
  simp only [mul_pow,integral_const_mul,hm,hq,capConditional]
  ring

end
end V8.RealModel
