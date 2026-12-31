import V8Math.ConditionalSampler
import V8Math.SignVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X T : Type} [MeasurableSpace X] [MeasurableSpace T] {P : Measure X}
    {t : X → T} {v : X → ℝ} {m w : T → ℝ}

def normalDraw (m w : T → ℝ) (p : T × ℝ) := m p.1+√(w p.1)*p.2

theorem normalDraw_meas (hm : Measurable m) (hw : Measurable w) :
    Measurable (normalDraw m w) := by
  unfold normalDraw
  fun_prop

omit [MeasurableSpace T] in
theorem normalDraw_mean (m w : T → ℝ) (a : T) :
    (∫ z, normalDraw m w (a,z) ∂standardG) = m a := by
  change (∫ z, m a+√(w a)*z ∂standardG) = m a
  rw [integral_add (integrable_const _) ((standardG_memLp.integrable (by norm_num)).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_id_gaussianReal,mul_zero,add_zero]

omit [MeasurableSpace T] in
theorem normalDraw_variance (m : T → ℝ) (hw : ∀ a, 0 ≤ w a) (a : T) :
    (∫ z, (normalDraw m w (a,z)-m a)^2 ∂standardG) = w a := by
  simp only [normalDraw,add_sub_cancel_left,mul_pow,Real.sq_sqrt (hw a),
    integral_const_mul,standardG_second,mul_one]

variable [IsProbabilityMeasure P]

theorem ConditionalSampler.normal_mean (h : ConditionalSampler P t v standardG (normalDraw m w))
    (hi : Integrable v P) : ConditionalView t P v m := by
  have hm := h.expect hi
  simp only [normalDraw_mean] at hm
  exact hm

theorem ConditionalSampler.normal_variance
    (h : ConditionalSampler P t v standardG (normalDraw m w))
    (hi : MemLp v 2 P) (hw : ∀ a, 0 ≤ w a) :
    ConditionalView t P (fun x => (v x-m (t x))^2) w := by
  have hm := h.normal_mean (hi.integrable (by norm_num))
  have hf : Measurable (fun p : T × ℝ => (p.2-m p.1)^2) :=
    (measurable_snd.sub (hm.1.comp measurable_fst)).pow_const _
  have hp : MeasurePreserving t P (P.map t) := ⟨h.observed,rfl⟩
  have hx := (conditionalView_lp hp hm (by norm_num) hi).comp_measurePreserving hp
  have he := (h.transform hf).expect (hi.sub hx).integrable_sq
  simp only [normalDraw_variance m hw] at he
  exact he

theorem ConditionalSampler.normal_second
    (h : ConditionalSampler P t v standardG (normalDraw m w))
    (hi : MemLp v 2 P) (hw : ∀ a, 0 ≤ w a) :
    ConditionalView t P (fun x => v x^2) (fun a => w a+m a^2) := by
  have hv := (h.transform (f := fun p => p.2^2) (measurable_snd.pow_const _)).expect hi.integrable_sq
  have he (a : T) : (∫ z, normalDraw m w (a,z)^2 ∂standardG) = w a+m a^2 := by
    have h₀ : MemLp (fun z => normalDraw m w (a,z)) 2 standardG :=
      by
        change MemLp (fun z => m a+√(w a)*z) 2 standardG
        exact (memLp_const (m a)).add (standardG_memLp.const_mul (√(w a)))
    have hs := mean_sq_center h₀ (m a)
    rw [normalDraw_mean,normalDraw_variance m hw] at hs
    linarith only [hs]
  simp_rw [he] at hv
  exact hv

end
end V8.RealModel
