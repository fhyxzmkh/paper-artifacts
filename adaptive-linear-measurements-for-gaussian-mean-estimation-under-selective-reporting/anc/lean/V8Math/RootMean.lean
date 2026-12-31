import V8Math.GroupRead
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rms {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) :=
  √(∫ x, f x^2 ∂P)

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {Q : Measure X} {f g : Ω → ℝ}

theorem rms_nonneg (P : Measure Ω) (f : Ω → ℝ) : 0 ≤ rms P f := Real.sqrt_nonneg _

theorem rms_sq (P : Measure Ω) (f : Ω → ℝ) :
    rms P f^2 = ∫ x, f x^2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem rms_lp (hf : MemLp f 2 P) : rms P f = ‖hf.toLp f‖ := by
  rw [rms,realLp_square hf,Real.sqrt_sq (norm_nonneg _)]

theorem rms_add (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    rms P (fun x => f x+g x) ≤ rms P f + rms P g := by
  change rms P (f+g) ≤ _
  rw [rms_lp (hf.add hg),MemLp.toLp_add,rms_lp hf,rms_lp hg]
  exact norm_add_le _ _

theorem rms_scale (P : Measure Ω) (a : ℝ) (f : Ω → ℝ) :
    rms P (fun x => a*f x) = |a| * rms P f := by
  simp only [rms,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem rms_const (P : Measure Ω) [IsFiniteMeasure P] (a : ℝ) :
    rms P (fun _ => a) ≤ |a| * √(P.real univ) := by
  rw [rms,integral_const,smul_eq_mul,mul_comm (P.real _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

theorem rms_le (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (h : ∀ᵐ x ∂P, |f x| ≤ g x) : rms P f ≤ rms P g := by
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae hf.integrable_sq hg.integrable_sq
  filter_upwards [h] with x hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem rms_external [SFinite P] [SFinite Q] (f : Ω → ℝ) (g : X → ℝ) :
    rms (P.prod Q) (fun x => f x.1*g x.2) = rms P f*rms Q g := by
  simp only [rms,mul_pow]
  rw [integral_prod_mul (fun x => f x^2) (fun x => g x^2),
    Real.sqrt_mul (integral_nonneg (fun x => sq_nonneg _))]

theorem external_lp [SFinite P] [SFinite Q] {v : X → ℝ} (hf : MemLp f 2 P) (hv : MemLp v 2 Q) :
    MemLp (fun x => f x.1*v x.2) 2 (P.prod Q) := by
  have hm : AEStronglyMeasurable (fun x => f x.1*v x.2) (P.prod Q) :=
    hf.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp_rw [mul_pow]
  exact hf.integrable_sq.mul_prod hv.integrable_sq

end
end V8.RealModel
