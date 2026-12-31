import V8Math.HeatApproxAE

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
open InformationTheory
variable {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

def gMass (f : ℝ → ℝ) := ∫ x, f x ∂standardG
def gFirst (f : ℝ → ℝ) := ∫ x, x*f x ∂standardG
def gEnt (f : ℝ → ℝ) := ∫ x, f x * Real.log (f x) ∂standardG
def unitMass (f : ℝ → ℝ) (x : ℝ) := f x / gMass f

structure EntropyWeight (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f standardG
  first : Integrable (fun x => x*f x) standardG
  logInt : Integrable (fun x => f x*Real.log (f x)) standardG
  mass : 0 < gMass f

structure EntropyLimit (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  value : ∀ᵐ x ∂standardG, Tendsto (fun n => g n x) atTop (𝓝 (f x))
  mass : Tendsto (fun n => gMass (g n)) atTop (𝓝 (gMass f))
  first : Tendsto (fun n => gFirst (g n)) atTop (𝓝 (gFirst f))
  entropy : Tendsto (fun n => gEnt (g n)) atTop (𝓝 (gEnt f))

theorem HeatDatum.weight (u : HeatDatum) : EntropyWeight u.f := by
  have hi := u.fb.integrable (μ := standardG) u.fc.measurable
  have hm := integral_mono (integrable_const u.m) hi u.lower
  rw [integral_const,probReal_univ,one_smul] at hm
  exact ⟨u.fc.measurable,fun x => u.mp.le.trans (u.lower x),hi,
    u.fb.mul_integrable u.fc.measurable (standardG_memLp.integrable (by norm_num)),
    (u.fb.log u.mp u.lower).mul_integrable u.fc.measurable.log hi,u.mp.trans_le hm⟩

namespace EntropyWeight

theorem unitMass_one (hf : EntropyWeight f) : gMass (unitMass f) = 1 := by
  unfold unitMass gMass
  rw [integral_div]
  exact div_self hf.mass.ne'

theorem normalize_log (hf : EntropyWeight f) (x : ℝ) :
    unitMass f x*Real.log (unitMass f x) =
      (f x * Real.log (f x)-f x * Real.log (gMass f))/gMass f := by
  unfold unitMass
  by_cases h : f x = 0
  · simp [h]
  rw [Real.log_div h hf.mass.ne']
  ring

theorem normalize (hf : EntropyWeight f) : EntropyWeight (unitMass f) := by
  refine ⟨hf.meas.div_const _,fun x => div_nonneg (hf.nonneg x) hf.mass.le,
    hf.integrable.div_const _,?_,?_,by rw [hf.unitMass_one];norm_num⟩
  · simp_rw [unitMass,← mul_div_assoc]
    exact hf.first.div_const _
  · simp_rw [hf.normalize_log]
    exact (hf.logInt.sub (hf.integrable.mul_const _)).div_const _

theorem normalize_first (f : ℝ → ℝ) : gFirst (unitMass f) = gFirst f / gMass f := by
  simp only [gFirst,unitMass,← mul_div_assoc,integral_div]

theorem normalize_entropy (hf : EntropyWeight f) :
    gEnt (unitMass f) = (gEnt f - gMass f * Real.log (gMass f))/gMass f := by
  simp only [gEnt,hf.normalize_log]
  rw [integral_div,integral_sub hf.logInt (hf.integrable.mul_const _),integral_mul_const]
  rfl

end EntropyWeight

theorem EntropyLimit.normalize (h : EntropyLimit g f) (hg : ∀ n, EntropyWeight (g n))
    (hf : EntropyWeight f) (hn : gMass f = 1) :
    EntropyLimit (fun n => unitMass (g n)) f := by
  have hm := h.mass
  rw [hn] at hm
  constructor
  · filter_upwards [h.value] with x hx
    simpa only [unitMass,div_one] using! hx.div hm one_ne_zero
  · simp only [fun n => (hg n).unitMass_one,hn]
    exact tendsto_const_nhds
  · simp only [EntropyWeight.normalize_first]
    simpa only [div_one] using! h.first.div hm one_ne_zero
  · simp only [fun n => (hg n).normalize_entropy]
    have hz := h.mass.log hf.mass.ne'
    rw [hn,Real.log_one] at hz
    simpa only [mul_zero,sub_zero,div_one] using! (h.entropy.sub (hm.mul hz)).div hm one_ne_zero

end
end V8.RealModel
