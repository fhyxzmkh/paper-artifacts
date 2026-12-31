import V8Math.HarmonicDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

variable [IsProbabilityMeasure G]

theorem harmonic_log (hf : PositiveDensity G f) (hg : PositiveDensity G g) (x : Ω) :
    log (normalizedHarmonic G f g x) = log (f x)+log (g x)-
      log (arithmeticDensity f g x)-log (harmonicMass G f g) := by
  rw [normalizedHarmonic,log_div (harmonicDensity_pos hf hg x).ne' (harmonic_mass hf hg).1.ne',
    harmonicDensity,log_div (mul_pos (hf.pos _) (hg.pos _)).ne' (arithmeticDensity_pos hf hg _).ne',
    log_mul (hf.pos _).ne' (hg.pos _).ne']

theorem harmonic_density (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    PositiveDensity G (normalizedHarmonic G f g) := by
  have hz := (harmonic_mass hf hg).1
  have hm := arithmetic_density hf hg
  have hk : Measurable (harmonicDensity f g) := (hf.meas.mul hg.meas).div hm.meas
  refine ⟨hk.div_const _,fun x => div_pos (harmonicDensity_pos hf hg x) hz,
    (harmonic_int hf hg).div_const _,?_,?_⟩
  · simp_rw [harmonic_log hf hg]
    exact ((hf.log_int.add hg.log_int).sub hm.log_int).sub (integrable_const _)
  · unfold normalizedHarmonic
    rw [integral_div]
    exact div_self hz.ne'

theorem harmonic_log_integral (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    (∫ x, log (normalizedHarmonic G f g x) ∂G) = (∫ x, log (f x) ∂G) +
      (∫ x, log (g x) ∂G) - (∫ x, log (arithmeticDensity f g x) ∂G) -
      log (harmonicMass G f g) := by
  have hm := arithmetic_density hf hg
  have hi : Integrable (fun x => log (f x)+log (g x)) G := hf.log_int.add hg.log_int
  have hj : Integrable (fun x => log (f x)+log (g x)-log (arithmeticDensity f g x)) G :=
    hi.sub hm.log_int
  simp_rw [harmonic_log hf hg]
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_sub hi hm.log_int,integral_add hf.log_int hg.log_int]

theorem harmonic_KL_identity (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    (klDiv G (byDensity G f)).toReal + (klDiv G (byDensity G g)).toReal =
    (klDiv G (byDensity G (arithmeticDensity f g))).toReal +
    (klDiv G (byDensity G (normalizedHarmonic G f g))).toReal - log (harmonicMass G f g) := by
  rw [hf.reverse.2,hg.reverse.2,(arithmetic_density hf hg).reverse.2,
    (harmonic_density hf hg).reverse.2,harmonic_log_integral hf hg]
  ring

theorem harmonic_mass_lower (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    1-(klDiv G (byDensity G f)).toReal - (klDiv G (byDensity G g)).toReal ≤ harmonicMass G f g := by
  have h := log_le_sub_one_of_pos (harmonic_mass hf hg).1
  have he := harmonic_KL_identity hf hg
  have hn := ENNReal.toReal_nonneg (a := klDiv G (byDensity G (arithmeticDensity f g)))
  have hm := ENNReal.toReal_nonneg (a := klDiv G (byDensity G (normalizedHarmonic G f g)))
  linarith

end
end V8.RealModel
