import V8Math.HarmonicEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

def posteriorAction (f g : Ω → ℝ) (u : ℝ) (x : Ω) := u*((f x-g x)/(f x+g x))

theorem posterior_meas (hf : PositiveDensity G f) (hg : PositiveDensity G g) (u : ℝ) :
    Measurable (posteriorAction f g u) :=
  ((hf.meas.sub hg.meas).div (hf.meas.add hg.meas)).const_mul _

theorem posterior_bdd (hf : PositiveDensity G f) (hg : PositiveDensity G g) (u : ℝ) (x : Ω) :
    |posteriorAction f g u x| ≤ |u| := by
  have h := add_pos (hf.pos x) (hg.pos x)
  rw [posteriorAction,abs_mul,abs_div,abs_of_pos h]
  refine mul_le_of_le_one_right (abs_nonneg _) ((div_le_one h).mpr ?_)
  rw [abs_le]
  constructor <;> linarith [hf.pos x,hg.pos x]

theorem posterior_identity (hf : PositiveDensity G f) (hg : PositiveDensity G g)
    (u z : ℝ) (x : Ω) :
    (f x*(z-u)^2+g x*(z- -u)^2)/2 = u^2*harmonicDensity f g x +
      arithmeticDensity f g x * (z-posteriorAction f g u x)^2 := by
  have h := add_pos (hf.pos x) (hg.pos x)
  unfold harmonicDensity arithmeticDensity posteriorAction
  field_simp
  ring

theorem posterior_excess (hf : PositiveDensity G f) (hg : PositiveDensity G g)
    {d : Ω → ℝ} (md : Measurable d) (bd : UniformBound d) (u : ℝ) :
    ((∫ x, (d x-u)^2 ∂byDensity G f)+(∫ x, (d x- -u)^2 ∂byDensity G g))/2 =
      u^2*harmonicMass G f g +
      ∫ x, arithmeticDensity f g x * (d x-posteriorAction f g u x)^2 ∂G := by
  have h1 := ((bd.sub (UniformBound.const u)).sq).mul_integrable
    ((md.sub_const _).pow_const 2) hf.int
  have h2 := ((bd.sub (UniformBound.const (-u))).sq).mul_integrable
    ((md.sub_const _).pow_const 2) hg.int
  have hp : UniformBound (posteriorAction f g u) := ⟨_,abs_nonneg _,posterior_bdd hf hg u⟩
  have hi := (bd.sub hp).sq.mul_integrable ((md.sub (posterior_meas hf hg u)).pow_const 2)
    (arithmetic_density hf hg).int
  rw [hf.integral,hg.integral,← integral_add h1 h2,← integral_div]
  simp_rw [posterior_identity hf hg]
  rw [integral_add ((harmonic_int hf hg).const_mul _) hi,integral_const_mul]
  rfl

theorem harmonic_bayes (hf : PositiveDensity G f) (hg : PositiveDensity G g)
    (u : ℝ) :
    ((∫ x, (posteriorAction f g u x-u)^2 ∂byDensity G f) +
     (∫ x, (posteriorAction f g u x- -u)^2 ∂byDensity G g))/2 = u^2*harmonicMass G f g := by
  rw [posterior_excess hf hg (posterior_meas hf hg u) ⟨_,abs_nonneg _,posterior_bdd hf hg u⟩]
  simp

end
end V8.RealModel
