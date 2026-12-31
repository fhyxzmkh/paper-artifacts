import V8Math.SmoothPair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P : Measure Ω} {f : Ω → ℝ}

def byDensity (G : Measure Ω) (f : Ω → ℝ) := G.withDensity (fun x => ENNReal.ofReal (f x))
def likelihoodAgainst (G P : Measure Ω) (x : Ω) := exp (-llr G P x)

structure PositiveDensity (G : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 < f x
  int : Integrable f G
  log_int : Integrable (fun x => log (f x)) G
  one : (∫ x, f x ∂G) = 1

theorem PositiveDensity.prob (hf : PositiveDensity G f) : IsProbabilityMeasure (byDensity G f) := by
  constructor
  rw [byDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.int (ae_of_all _ fun x => (hf.pos x).le),
    hf.one,ENNReal.ofReal_one]

theorem PositiveDensity.integral (hf : PositiveDensity G f) (h : Ω → ℝ) :
    (∫ x, h x ∂byDensity G f) = ∫ x, f x*h x ∂G := by
  rw [byDensity,integral_withDensity_eq_integral_toReal_smul hf.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hf.pos x).le,smul_eq_mul]

variable [IsProbabilityMeasure G]

theorem PositiveDensity.reverse (hf : PositiveDensity G f) :
    klDiv G (byDensity G f) ≠ ⊤ ∧
    (klDiv G (byDensity G f)).toReal = -(∫ x, log (f x) ∂G) := by
  let _ := hf.prob
  have ha : G ≪ byDensity G f :=
    withDensity_absolutelyContinuous' hf.meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hf.pos x)).ne')
  have he : llr G (byDensity G f) =ᵐ[G] fun x => -log (f x) := by
    filter_upwards [neg_llr ha,Measure.rnDeriv_withDensity G hf.meas.ennreal_ofReal] with x hx hx'
    change -llr G (byDensity G f) x = log (((byDensity G f).rnDeriv G x).toReal) at hx
    rw [show (byDensity G f).rnDeriv G x = ENNReal.ofReal (f x) from hx',
      ENNReal.toReal_ofReal (hf.pos x).le] at hx
    exact neg_eq_iff_eq_neg.mp hx
  have hi := hf.log_int.neg.congr he.symm
  refine ⟨klDiv_ne_top ha hi,?_⟩
  rw [toReal_klDiv ha hi,integral_congr_ae he,integral_neg,probReal_univ,probReal_univ,
    add_sub_cancel_right]

theorem positiveDensity_of_reverse [IsProbabilityMeasure P] (ha : P ≪ G)
    (hk : klDiv G P ≠ ⊤) :
    PositiveDensity G (likelihoodAgainst G P) ∧ byDensity G (likelihoodAgainst G P) = P := by
  obtain ⟨hg,hi⟩ := klDiv_ne_top_iff.mp hk
  have he : (fun x => ENNReal.ofReal (likelihoodAgainst G P x)) =ᵐ[G] P.rnDeriv G := by
    filter_upwards [exp_neg_llr hg,Measure.rnDeriv_lt_top P G] with x hx hx'
    rw [likelihoodAgainst,hx,ENNReal.ofReal_toReal hx'.ne]
  have hd : byDensity G (likelihoodAgainst G P) = P :=
    (withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq _ _ ha)
  have hf : Integrable (likelihoodAgainst G P) G :=
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := G)).congr (exp_neg_llr hg).symm
  refine ⟨⟨(measurable_llr G P).neg.exp,fun _ => exp_pos _,hf,?_,?_⟩,hd⟩
  · simp only [likelihoodAgainst,log_exp]
    exact hi.neg
  · have h := congrArg (fun μ : Measure Ω => μ univ) hd
    change byDensity G (likelihoodAgainst G P) univ = P univ at h
    rw [byDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => (exp_pos _).le),
      measure_univ,ENNReal.ofReal_eq_one] at h
    exact h

end
end V8.RealModel
