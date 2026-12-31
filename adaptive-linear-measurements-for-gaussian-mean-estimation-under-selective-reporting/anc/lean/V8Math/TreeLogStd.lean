import V8Math.TreeTailTransport
import V8Math.TreeIntegratedMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel
noncomputable section
namespace Search

theorem tailIntensity_log_integral_bound {P : Measure ℝ} {μ ε t : ℝ} {n : ℕ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) {g : ℝ → ℝ} (mg : Measurable g)
    (hg : ∀ x, 0 ≤ g x) (hi : Integrable g volume) :
    let f := fun y => log (tailIntensity P n y)
    IntegrableOn (g ∘ f) (Ici (treeBaseTail t)) ∧
      (∫ y in Ici (treeBaseTail t), g (f y)) ≤ (6/t)*(∫ s, g s) := by
  intro f
  let ν := volume.restrict (Ici (treeBaseTail t))
  have mf : Measurable f := tailIntensity_log_measurable (hp.full (by linarith [he.2])) _
  have ht0 : 0 < t := by linarith
  have hdom : ν.map f ≤ ENNReal.ofReal (6/t) • (volume : Measure ℝ) :=
    tailIntensity_log_volume_le hp hμ he hn ht
  have hId : Integrable g (ENNReal.ofReal (6/t) • (volume : Measure ℝ)) :=
    hi.smul_measure ENNReal.ofReal_ne_top
  have hF : Integrable g (ν.map f) := hId.mono_measure hdom
  refine ⟨hF.comp_measurable mf,?_⟩
  change (∫ y, g (f y) ∂ν) ≤ _
  rw [← integral_map mf.aemeasurable mg.aestronglyMeasurable]
  apply (integral_mono_measure hdom (ae_of_all _ hg) hId).trans_eq
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

def capStdLogEnvelope (k ζ C s : ℝ) : ℝ :=
  if s ≤ log (2*k) then √ζ*exp (s/2) else √(32*C)*k*exp (-s)

theorem capStdLogEnvelope_meas (k ζ C : ℝ) : Measurable (capStdLogEnvelope k ζ C) := by
  exact (measurable_const.mul (measurable_id'.div_const 2).exp).ite measurableSet_Iic
    (measurable_const.mul measurable_id'.neg.exp)

private theorem capStdLogEnvelope_integral_calc (k ζ C : ℝ) :
    Integrable (capStdLogEnvelope k ζ C) volume ∧
    (∫ s, capStdLogEnvelope k ζ C s) =
      √ζ*(exp (log (2*k)/2)/(1/2))+√(32*C)*k*exp (-log (2*k)) := by
  let z := log (2*k)
  let g := fun s => √ζ*exp (s/2)
  let h := fun s => √(32*C)*k*exp (-s)
  have hg : IntegrableOn g (Iic z) := by
    have heq (s : ℝ) : (1/2)*s = s/2 := by ring
    simpa only [IntegrableOn,g,heq] using
      (integrableOn_exp_mul_Iic (a:=1/2) (by norm_num) z).const_mul (√ζ)
  have hh : IntegrableOn h (Ioi z) := (integrableOn_exp_neg_Ioi z).const_mul _
  have eqn : capStdLogEnvelope k ζ C = fun s => (Iic z).indicator g s+(Ioi z).indicator h s := by
    funext s
    rcases le_or_gt s z with hs|hs
    · have hs' : s ∈ Iic z := hs
      have hn : s ∉ Ioi z := not_lt.mpr hs
      simp only [indicator_of_mem hs',indicator_of_notMem hn,add_zero]
      exact ite_eq_left hs
    · have hs' : s ∈ Ioi z := hs
      have hn : s ∉ Iic z := hs.not_ge
      simp only [indicator_of_notMem hn,indicator_of_mem hs',zero_add]
      exact ite_eq_right hs.not_ge
  have hi := (integrable_indicator_iff measurableSet_Iic).mpr hg
  have hj := (integrable_indicator_iff measurableSet_Ioi).mpr hh
  rw [eqn]
  refine ⟨hi.add hj ,?_⟩
  rw [integral_add hi hj,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi]
  have he : (∫ s in Iic z, exp (s/2)) = exp (z/2)/(1/2) := by
    simpa only [div_eq_mul_inv,mul_comm,one_div,one_mul] using integral_exp_mul_Iic (a:=1/2) (by norm_num) z
  rw [show g = fun s => √ζ*exp (s/2) from rfl,
    show h = fun s => (√(32*C)*k)*exp (-s) from rfl,integral_const_mul,integral_const_mul,he,integral_exp_neg_Ioi]

theorem capStdLogEnvelope_integral {k ζ C : ℝ} (hk : 0 < k) :
    Integrable (capStdLogEnvelope k ζ C) volume ∧
    (∫ s, capStdLogEnvelope k ζ C s) = 2*√ζ*√(2*k)+√(32*C)/2 := by
  have h := capStdLogEnvelope_integral_calc k ζ C
  refine ⟨h.1,h.2.trans ?_⟩
  have hk' : 0 < 2*k := by positivity
  have hmid : exp (log (2*k)/2) = √(2*k) := by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [← exp_natCast_mul,sq_sqrt hk'.le]
    push_cast
    rw [show 2*(log (2*k)/2) = log (2*k) by ring,exp_log hk']
  rw [hmid,exp_neg,exp_log hk']
  field_simp [hk.ne']

theorem capStdLogEnvelope_nonneg {k ζ C : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ capStdLogEnvelope k ζ C s := by
  unfold capStdLogEnvelope
  split <;> positivity

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem cap_difference_second_envelope {X Y : Ω → ℝ} {k ζ C center : ℝ}
    (hk : 1 ≤ k) (hc : 0 < center) (hζ : 0 ≤ ζ) (hC : 0 ≤ C)
    (mX : AEMeasurable X P) (mY : AEMeasurable Y P)
    (hX0 : ∀ᵐ z ∂P, 0 ≤ X z) (hY0 : ∀ᵐ z ∂P, 0 ≤ Y z)
    (hi : Integrable (fun z => (X z-Y z)^2) P)
    (hiX : Integrable (fun z => (X z-center)^4) P) (hiY : Integrable (fun z => (Y z-center)^4) P)
    (h₂ : (∫ z, (X z-Y z)^2 ∂P) ≤ ζ*center)
    (h₄ : (∫ z, (X z-center)^4 ∂P)+(∫ z, (Y z-center)^4 ∂P) ≤ C*(center+center^2)) :
    (∫ z, (min (X z) k-min (Y z) k)^2 ∂P) ≤ (capStdLogEnvelope k ζ C (log center))^2 := by
  have hk' : 0 < 2*k := by linarith
  rcases le_or_gt center (2*k) with h|h
  · have hl := log_le_log hc h
    rw [capStdLogEnvelope,ite_eq_left hl,mul_pow,sq_sqrt hζ,← exp_natCast_mul]
    push_cast
    rw [show 2*(log center/2) = log center by ring,exp_log hc]
    exact (cap_difference_second k mX mY hi).2.trans h₂
  · have hl := log_lt_log hk' h
    rw [capStdLogEnvelope,ite_eq_right hl.not_ge,mul_pow,mul_pow,sq_sqrt (by positivity),
      exp_neg,exp_log hc,inv_pow]
    have hf := (cap_difference_second_far mX mY hX0 hY0 (zero_le_one.trans hk) hc h.le hiX hiY).2
    have hcc : center+center^2 ≤ 2*center^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ center by linarith) hc.le]
    calc
      _ ≤ 16*k^2/center^4*(C*(2*center^2)) :=
        hf.trans (mul_le_mul_of_nonneg_left
          (h₄.trans (mul_le_mul_of_nonneg_left hcc hC)) (by positivity))
      _ = _ := by field_simp; ring

end Search
end
end V8.RealModel

