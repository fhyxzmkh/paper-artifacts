import V8Math.PositiveDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

def arithmeticDensity (f g : Ω → ℝ) (x : Ω) := (f x+g x)/2
def harmonicDensity (f g : Ω → ℝ) (x : Ω) := f x*g x/arithmeticDensity f g x
def harmonicMass (G : Measure Ω) (f g : Ω → ℝ) := ∫ x, harmonicDensity f g x ∂G
def normalizedHarmonic (G : Measure Ω) (f g : Ω → ℝ) (x : Ω) :=
  harmonicDensity f g x / harmonicMass G f g

theorem arithmeticDensity_pos (hf : PositiveDensity G f) (hg : PositiveDensity G g) (x : Ω) :
    0 < arithmeticDensity f g x := div_pos (add_pos (hf.pos _) (hg.pos _)) (by norm_num)

theorem harmonicDensity_pos (hf : PositiveDensity G f) (hg : PositiveDensity G g) (x : Ω) :
    0 < harmonicDensity f g x :=
  div_pos (mul_pos (hf.pos _) (hg.pos _)) (arithmeticDensity_pos hf hg _)

theorem harmonicDensity_le (hf : PositiveDensity G f) (hg : PositiveDensity G g) (x : Ω) :
    harmonicDensity f g x ≤ arithmeticDensity f g x := by
  rw [harmonicDensity,div_le_iff₀ (arithmeticDensity_pos hf hg _),arithmeticDensity]
  nlinarith [sq_nonneg (f x-g x)]

theorem log_average_order {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |log ((a+b)/2)| ≤ |log a|+|log b| := by
  have h : a ≤ (a+b)/2 := by linarith
  have hh : (a+b)/2 ≤ b := by linarith
  rw [abs_le]
  constructor <;> linarith [log_le_log ha h,log_le_log (ha.trans_le h) hh,
    le_abs_self (log b),neg_le_abs (log a),abs_nonneg (log a),abs_nonneg (log b)]

theorem arithmetic_density (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    PositiveDensity G (arithmeticDensity f g) := by
  have hm : Measurable (arithmeticDensity f g) := (hf.meas.add hg.meas).div_const _
  refine ⟨hm,arithmeticDensity_pos hf hg,(hf.int.add hg.int).div_const _,?_,?_⟩
  · apply (hf.log_int.abs.add hg.log_int.abs).mono' hm.log.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖log ((f x+g x)/2)‖ ≤ |log (f x)|+|log (g x)|
    rw [Real.norm_eq_abs]
    rcases le_total (f x) (g x) with h|h
    · exact log_average_order (hf.pos _) h
    · rw [add_comm (f x),add_comm |log (f x)|]
      exact log_average_order (hg.pos _) h
  · unfold arithmeticDensity
    rw [integral_div,integral_add hf.int hg.int,hf.one,hg.one]
    norm_num

theorem harmonic_int (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    Integrable (harmonicDensity f g) G := by
  have ht := arithmetic_density hf hg
  have hm : Measurable (harmonicDensity f g) := (hf.meas.mul hg.meas).div ht.meas
  exact ht.int.mono' hm.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (harmonicDensity_pos hf hg x).le).le.trans (harmonicDensity_le hf hg x))

theorem harmonic_mass [IsProbabilityMeasure G] (hf : PositiveDensity G f)
    (hg : PositiveDensity G g) : harmonicMass G f g ∈ Ioc (0:ℝ) 1 := by
  have hi := harmonic_int hf hg
  have ht := arithmetic_density hf hg
  refine ⟨?_,(integral_mono hi ht.int (harmonicDensity_le hf hg)).trans_eq ht.one⟩
  apply (integral_pos_iff_support_of_nonneg (fun x => (harmonicDensity_pos hf hg x).le) hi).mpr
  have he : Function.support (harmonicDensity f g) = univ :=
    eq_univ_of_forall (fun x => (harmonicDensity_pos hf hg x).ne')
  rw [he,measure_univ]
  exact zero_lt_one

end
end V8.RealModel
