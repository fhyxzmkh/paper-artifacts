import AuxiliaryBridge
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1400000
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def probAt (k : PhysicalKernel Ω X) (m : AuxWord) (w : Ω) :=
  k.prob m (k.input w)

def valueAt (k : PhysicalKernel Ω X) (f : AuxWord → Ω → ℝ) :=
  ∑' m, ∫ w, probAt k m w * f m w ∂k.law

structure Payable (k : PhysicalKernel Ω X) (f : AuxWord → Ω → ℝ) : Prop where
  each : ∀ m, Integrable (fun w => probAt k m w * f m w) k.law
  all : Summable (fun m => ∫ w, probAt k m w * f m w ∂k.law)

variable (k : PhysicalKernel Ω X)

theorem probAt_bounds (m : AuxWord) (w : Ω) :
    probAt k m w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨k.nonneg m (k.input w), by
    simpa only [sum_singleton,probAt] using
      sum_le_hasSum ({m} : Finset AuxWord) (fun i _ => k.nonneg i (k.input w)) (k.total (k.input w))⟩

theorem probAt_measurable (m : AuxWord) : Measurable (probAt k m) :=
  (k.hp m).comp k.hx

theorem probAt_integrable [IsProbabilityMeasure k.law] (m : AuxWord) :
    Integrable (probAt k m) k.law := by
  apply (integrable_const (μ:=k.law) (1:ℝ)).mono' (probAt_measurable k m).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (probAt_bounds k m w).1]
  exact (probAt_bounds k m w).2

theorem probAt_mass [IsProbabilityMeasure k.law] :
    HasSum (fun m => ∫ w, probAt k m w ∂k.law) 1 := by
  have h (w : Ω) : HasSum (fun m => probAt k m w) 1 := k.total _
  have h1 : Integrable (fun w => ∑' m, probAt k m w) k.law := by
    simp_rw [fun w => (h w).tsum_eq]
    exact integrable_const _
  have hm := hasSum_integral_of_dominated_convergence
    (μ:=k.law) (F:=probAt k) (f:=fun _ => 1) (probAt k)
    (fun m => (probAt_measurable k m).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (probAt_bounds k m w).1])
    (Filter.Eventually.of_forall fun w => (h w).summable) h1
    (Filter.Eventually.of_forall h)
  simpa using hm

theorem probAt_log [IsProbabilityMeasure k.law] (m : AuxWord) :
    Integrable (fun x => probAt k m x * (Real.log (probAt k m x) -
        Real.log (∫ y, probAt k m y ∂k.law))) k.law := by
  have h : Integrable (fun x => probAt k m x * Real.log (probAt k m x)) k.law := by
    apply (integrable_const (μ:=k.law) (1:ℝ)).mono'
      ((probAt_measurable k m).mul (probAt_measurable k m).log).aestronglyMeasurable
    filter_upwards with x
    obtain ⟨h0,h1⟩ := probAt_bounds k m x
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))]
    rcases h0.eq_or_lt with hz|hp
    · simp [← hz]
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at he
    have he' := mul_le_mul_of_nonneg_left he hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at he'
    linarith
  simp_rw [mul_sub]
  exact h.sub ((probAt_integrable k m).mul_const _)

theorem length_under_input (m : AuxWord) :
    (∫ w, probAt k m w ∂k.law) = ∫ x, k.prob m x ∂k.law.map k.input := by
  exact (integral_map k.hx.aemeasurable (k.hp m).aestronglyMeasurable).symm

def wordLengthFinite (k : PhysicalKernel Ω X) :=
  Summable (fun m : AuxWord => (m.1:ℝ) * ∫ w, probAt k m w ∂k.law)

theorem wordLength_sum (h : wordLengthFinite k) :
    HasSum (fun m : AuxWord => (m.1:ℝ) * ∫ w, probAt k m w ∂k.law) (physicalLength k) := by
  unfold physicalLength
  simp_rw [← length_under_input k]
  exact Summable.hasSum h


def contrast (f g : AuxWord → Ω → ℝ) (a b : ℝ) (m : AuxWord) (x : Ω) :=
  a*f m x - b*g m x

theorem contrast_integrable {f g : AuxWord → Ω → ℝ} (hf : Payable k f)
    (hg : Payable k g) (a b : ℝ) (m : AuxWord) :
    Integrable (fun x => probAt k m x * contrast f g a b m x) k.law := by
  have he : (fun x => probAt k m x * contrast f g a b m x) =
      (fun x => a*(probAt k m x*f m x)) - (fun x => b*(probAt k m x*g m x)) := by
    funext x
    simp only [contrast,Pi.sub_apply]
    ring
  rw [he]
  exact ((hf.each m).const_mul _).sub ((hg.each m).const_mul _)

theorem contrast_mean {f g : AuxWord → Ω → ℝ} (hf : Payable k f)
    (hg : Payable k g) (a b : ℝ) :
    HasSum (fun m => ∫ x, probAt k m x * contrast f g a b m x ∂k.law)
      (a*valueAt k f - b*valueAt k g) := by
  have h := (hf.all.hasSum.mul_left a).sub (hg.all.hasSum.mul_left b)
  have e (m : AuxWord) : (∫ x, probAt k m x * contrast f g a b m x ∂k.law) =
      a*(∫ x, probAt k m x*f m x ∂k.law)-b*(∫ x, probAt k m x*g m x ∂k.law) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub ((hf.each m).const_mul a) ((hg.each m).const_mul b)]
    apply integral_congr_ae
    filter_upwards with x
    unfold contrast
    ring
  simp_rw [e]
  exact h

def channelSlice [IsProbabilityMeasure k.law] (length : wordLengthFinite k)
    {f g : AuxWord → Ω → ℝ} (hf : Payable k f) (hg : Payable k g) (a b : ℝ)
    (mgf : ∀ m, Integrable (fun w => Real.exp (contrast f g a b m w)) k.law ∧
      (∫ w, Real.exp (contrast f g a b m w) ∂k.law) ≤ 1) : PublicSlice Ω where
  law := k.law
  prob := inferInstance
  p := probAt k
  W := contrast f g a b
  L := physicalLength k
  G := a*valueAt k f-b*valueAt k g
  hp := fun m => Filter.Eventually.of_forall (probAt_bounds k m)
  hi := probAt_integrable k
  hk := probAt_log k
  hw := contrast_integrable k hf hg a b
  he := fun m => (mgf m).1
  hb := fun m => (mgf m).2
  mass := probAt_mass k
  length := wordLength_sum k length
  score := contrast_mean k hf hg a b

end Dropout

#print axioms Dropout.probAt_bounds
#print axioms Dropout.probAt_measurable
#print axioms Dropout.probAt_integrable
#print axioms Dropout.probAt_mass
#print axioms Dropout.probAt_log
#print axioms Dropout.length_under_input
#print axioms Dropout.wordLength_sum
#print axioms Dropout.contrast_integrable
#print axioms Dropout.contrast_mean
