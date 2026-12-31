import V8Math.EightGroups
import V8Math.PilotCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem RmsBound.mass_mean {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {f : Ω → ℝ} {a : ℝ}
    (hf : RmsBound Q f a) (hq : Q.real univ ≤ 1) :
    |∫ x, f x ∂Q| ≤ a := by
  have h : RmsBound Q (fun _ => 1) 1 :=
    RmsBound.of_uniform hq measurable_const zero_le_one (ae_of_all _ fun _ => abs_one.le)
  have hh := integral_cauchy hf.lp h.lp
  simp only [mul_one] at hh
  have hm := mul_le_mul hf.bound h.bound (rms_nonneg _ _) ((rms_nonneg _ _).trans hf.bound)
  rw [mul_one] at hm
  exact hh.trans hm

theorem RmsBound.cross_mean {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {f g : Ω → ℝ} {a b : ℝ} (hf : RmsBound Q f a) (hg : RmsBound Q g b) :
    |∫ x, f x*g x ∂Q| ≤ a*b :=
  (integral_cauchy hf.lp hg.lp).trans
    (mul_le_mul hf.bound hg.bound (rms_nonneg _ _) ((rms_nonneg _ _).trans hf.bound))

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

def goodA (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) := actualA ε h ∘ pilotZ n ε
def goodB (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) := actualB ε h ∘ pilotZ n ε
def goodRisk (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  ∫ y, capConditional ε h (pilotZ n ε y) ∂goodLaw n ε h

theorem pilot_good_abs (hh : BandShape h) {y : Fin n → ℝ} (hy : y ∈ pilotGood n ε h) :
    |pilotZ n ε y| ≤ 2.6 := by
  change |pilotZ n ε y-shapeBias h| ≤ 1.6 at hy
  have h₁ := abs_sub_le (pilotZ n ε y) (shapeBias h) 0
  simp only [sub_zero] at h₁
  linarith only [hy,h₁,hh.bias_bound]

theorem good_moments (hp : PilotBand n ε) (hh : BandShape h) :
    RmsBound (goodLaw n ε h) (goodA n ε h) 4.5 ∧
    RmsBound (goodLaw n ε h) (goodB n ε h) 1 := by
  let _ := hh.prob hp.unit
  have hv := (ae_restrict_mem (μ := pilotLaw n ε h) (pilotGood_meas n ε h)).mono
    fun _ hy => coarse_moments hh hp.small hp.pos (pilot_good_abs hh hy)
  exact ⟨RmsBound.of_uniform (goodLaw_le hp hh) (actualA_meas.comp (pilotZ_meas _ _))
      (by norm_num) (hv.mono fun _ u => u.1),
    RmsBound.of_uniform (goodLaw_le hp hh) (actualB_meas.comp (pilotZ_meas _ _))
      (by norm_num) (hv.mono fun _ u => u.2.le)⟩

theorem conditional_split (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :
    capConditional ε h (pilotZ n ε y) =
      pilotZ n ε y^2+8*ε^2*(2*(pilotZ n ε y*goodA n ε h y)+goodB n ε h y)
        +56*ε^4*goodA n ε h y^2 := by
  simp only [capConditional,goodA,goodB,Function.comp_apply,mul_assoc]

theorem conditional_integrable (hp : PilotBand n ε) (hh : BandShape h) :
    Integrable (fun y => capConditional ε h (pilotZ n ε y)) (goodLaw n ε h) := by
  let _ := hh.prob hp.unit
  have hz := (pilotZ_good hp hh).lp
  obtain ⟨ha,hb⟩ := good_moments hp hh
  simp_rw [conditional_split]
  exact (hz.integrable_sq.add ((((hz.integrable_mul ha.lp).const_mul 2).add
    (hb.lp.integrable (by norm_num))).const_mul _)).add (ha.lp.integrable_sq.const_mul _)

theorem goodRisk_eq (hp : PilotBand n ε) (hh : BandShape h) :
    goodRisk n ε h = (∫ y, pilotZ n ε y^2 ∂goodLaw n ε h)
      +8*ε^2*(2*(∫ y, pilotZ n ε y*goodA n ε h y ∂goodLaw n ε h)
        + (∫ y, goodB n ε h y ∂goodLaw n ε h))
      +56*ε^4*(∫ y, goodA n ε h y^2 ∂goodLaw n ε h) := by
  let _ := hh.prob hp.unit
  have hz := (pilotZ_good hp hh).lp
  obtain ⟨ha,hb⟩ := good_moments hp hh
  have hi : Integrable (fun y => 2*(pilotZ n ε y*goodA n ε h y)) (goodLaw n ε h) :=
    (hz.integrable_mul ha.lp).const_mul _
  have hj := hb.lp.integrable (by norm_num)
  have hk : Integrable (fun y => 8*ε^2*(2*(pilotZ n ε y*goodA n ε h y)+goodB n ε h y))
      (goodLaw n ε h) := (hi.add hj).const_mul (8*ε^2)
  have hl := ha.lp.integrable_sq.const_mul (56*ε^4)
  unfold goodRisk
  simp_rw [conditional_split]
  rw [integral_add (f := fun y => pilotZ n ε y^2+
      8*ε^2*(2*(pilotZ n ε y*goodA n ε h y)+goodB n ε h y)) (hz.integrable_sq.add hk) hl,integral_add hz.integrable_sq hk,
    integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul]

end
end V8.RealModel
