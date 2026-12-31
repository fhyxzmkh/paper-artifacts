import V8Math.MarkCharge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q p M t a : ℝ} {f : ℝ → ℝ}

variable {c : ℝ}

def afterGain (B q c M t a u z : ℝ) :=
  nextCharge B q c (M+gainDraw M t a u z) (t+a)

theorem afterGain_meas (B q c M t a u : ℝ) : Measurable (afterGain B q c M t a u) :=
  nextCharge_meas B q measurable_const (by unfold gainDraw;fun_prop) measurable_const

theorem afterGain_int (B c M u : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t+a) :
    Integrable (afterGain B q c M t a u) standardG := by
  apply Integrable.of_bound (afterGain_meas _ _ _ _ _ _ _).aestronglyMeasurable 1
  refine ae_of_all _ fun z => ?_
  have h := nextCharge_range B c (M+gainDraw M t a u z) (zero_le_one.trans hq) ht
  exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem afterGain_raw (hc : c < 1) (hq : 1 ≤ q) (ht : 0 ≤ t+a)
    (hv : 0 ≤ a-a^2/(1-t)) (B M u : ℝ) :
    (∫ z, afterGain B q c M t a u z ∂standardG) ≤
      B^2/q*(t+a)+(32*B)^2/q^2*((M+gainDrift M t a u)^2+(a-a^2/(1-t))) := by
  have hi := (newMean_lp M t a u).integrable_sq.const_mul ((32*B)^2/q^2)
  have hd : Integrable (fun z => rawCharge B q (M+gainDraw M t a u z) (t+a)) standardG :=
    (integrable_const _).add hi
  refine (integral_mono (afterGain_int B c M u hq ht) hd (fun z => ?_)).trans_eq ?_
  · simp only [afterGain,nextCharge,ite_eq_right hc.ne]
    exact min_le_right _ _
  · unfold rawCharge
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_const_mul,newMean_second M t a u hv]

theorem afterGain_inc (h : Survives B p M t) (hc : c < 1) (hp : p ≤ q) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hv : 0 ≤ a-a^2/(1-t)) (hr : rawCharge B q M t ≤ c) (u : ℝ) :
    (∫ z, afterGain B q c M t a u z ∂standardG) ≤
      c+10241*(B^2/q*a)*rangeWeight B u := by
  have hb := h.pos
  have hq' : 0 < q := by linarith
  have ht := add_nonneg h.lower ha
  have hw := rangeWeight_one B u
  have ha' : 0 ≤ B^2/q*a := by positivity
  have hf := le_mul_of_one_le_right ha' hw
  unfold rawCharge at hr
  by_cases hbig : q/B^2 < t+a
  · have he (z : ℝ) : afterGain B q c M t a u z = 1 := variance_mark hb hq' hbig _ _
    rw [integral_eq_const (ae_of_all _ he)]
    have hs : 1 ≤ B^2/q*(t+a) := by field_simp at hbig ⊢;linarith
    have hh : 0 ≤ (32*B)^2/q^2*M^2 := by positivity
    linarith
  · refine (afterGain_raw hc hq ht hv B M u).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (h.drift_inc hp hq ha (not_lt.mp hbig) u)
      (show 0 ≤ (32*B)^2/q^2 by positivity)
    have he : (32*B)^2/q^2*(10*a*q*rangeWeight B u) =
        10240*(B^2/q*a)*rangeWeight B u := by field_simp;ring
    linarith

end
end V8.RealModel
