import V8Math.OrderInverse
import V8Math.TravelBand
import V8Math.SignMoments

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

namespace Ranks

def centeredLaw (P : Measure ℝ) (μ : ℝ) := P.map (fun x => x-μ)

theorem centeredLaw_band {μ ε : ℝ} {P : Measure ℝ} (hp : InBand μ ε P) :
    InBand 0 ε (centeredLaw P μ) := by
  simpa [centeredLaw,sub_eq_add_neg] using hp.translate (-μ)

def clippedProbability (τ x : ℝ) := min x (2*τ)

def rightQuantile (P : Measure ℝ) (τ x : ℝ) := inverse P (1-clippedProbability τ x)

def leftQuantile (P : Measure ℝ) (τ x : ℝ) := -inverse P (clippedProbability τ x)

def gaussianEnvelope (weight τ x : ℝ) :=
  inverse (gaussianReal 0 1) (1-clippedProbability τ x/weight)

variable {n : ℕ} {ε t x : ℝ}

theorem Zone.probability_mem (z : Zone n ε t) (hx : 0 < x) :
    clippedProbability (cutoff t ε n) x ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_min hx (by linarith [z.tau_pos]),
    (min_le_right _ _).trans_lt (by linarith [z.tau_small])⟩

theorem Zone.lowerProbability_mem (z : Zone n ε t) (hx : 0 < x) :
    clippedProbability (cutoff t ε n) x/(1-ε) ∈ Ioo (0:ℝ) 1 := by
  have h := z.probability_mem hx
  obtain ⟨_,q,_,hq,_⟩ := rank_width (by linarith [z.big] : 4 ≤ t) z.sel.1 z.sel.2
    (by exact_mod_cast z.np) z.equation h.1 (min_le_right _ _)
  rw [← hq]
  have hg : FullCDF (gaussianReal 0 1) := gaussian_full 0 zero_lt_one
  have he := hg.tail q
  rw [real_tail,sub_zero] at he
  exact ⟨Q_pos _,by linarith [he,(hg.inside q).1]⟩

theorem Zone.upperProbability_mem (z : Zone n ε t) (hx : 0 < x) :
    clippedProbability (cutoff t ε n) x/(1+ε) ∈ Ioo (0:ℝ) 1 := by
  have hv := z.probability_mem hx
  have hp : 0 < 1+ε := by linarith [z.sel.1]
  exact ⟨div_pos hv.1 hp,
    (div_lt_one hp).mpr (hv.2.trans_le (by linarith [z.sel.1]))⟩

theorem gaussianEnvelope_tail {weight τ x : ℝ}
    (hx : clippedProbability τ x/weight ∈ Ioo (0:ℝ) 1) :
    Q (gaussianEnvelope weight τ x) = clippedProbability τ x/weight := by
  have hg : FullCDF (gaussianReal 0 1) := gaussian_full 0 zero_lt_one
  have he := hg.tail (gaussianEnvelope weight τ x)
  rw [real_tail,sub_zero,gaussianEnvelope,inverse_eq hg (complement_inside hx)] at he
  simpa only [gaussianEnvelope,sub_sub_cancel] using he

theorem Zone.gaussian_endpoints (z : Zone n ε t) :
    Endpoints (gaussianEnvelope (1+ε) (cutoff t ε n))
      (gaussianEnvelope (1-ε) (cutoff t ε n)) ε (cutoff t ε n) :=
  ⟨fun _ hx => gaussianEnvelope_tail (z.upperProbability_mem hx),
    fun _ hx => gaussianEnvelope_tail (z.lowerProbability_mem hx)⟩

theorem rightQuantile_band {P : Measure ℝ} {ε τ x : ℝ}
    (hp : InBand 0 ε P) (he : ε ≤ 1/2) (hx : clippedProbability τ x ∈ Ioo (0:ℝ) 1) :
    clippedProbability τ x ∈
      Icc ((1-ε)*Q (rightQuantile P τ x)) ((1+ε)*Q (rightQuantile P τ x)) := by
  have hf := hp.full (by linarith)
  have h := band_event he hp (measurableSet_Ioi (a := rightQuantile P τ x))
  have ht := hf.tail (rightQuantile P τ x)
  rw [rightQuantile,inverse_eq hf (complement_inside hx),sub_sub_cancel] at ht
  change P.real (Ioi (rightQuantile P τ x)) = clippedProbability τ x at ht
  rw [ht,real_tail,sub_zero] at h
  exact h

theorem leftQuantile_band {P : Measure ℝ} {ε τ x : ℝ}
    (hp : InBand 0 ε P) (he : ε ≤ 1/2) (hx : clippedProbability τ x ∈ Ioo (0:ℝ) 1) :
    clippedProbability τ x ∈
      Icc ((1-ε)*Q (leftQuantile P τ x)) ((1+ε)*Q (leftQuantile P τ x)) := by
  let _ := hp.1
  have hf := hp.full (by linarith)
  have h := band_event he hp (measurableSet_Iic (a := inverse P (clippedProbability τ x)))
  rw [gaussian_left_tail,sub_zero,← cdf_eq_real P,inverse_eq hf hx] at h
  exact h

theorem Zone.quantile_bracket (z : Zone n ε t) (hx : 0 < x) {y : ℝ}
    (hy : clippedProbability (cutoff t ε n) x ∈ Icc ((1-ε)*Q y) ((1+ε)*Q y)) :
    y ∈ Icc (gaussianEnvelope (1-ε) (cutoff t ε n) x)
      (gaussianEnvelope (1+ε) (cutoff t ε n) x) := by
  constructor
  · by_contra! hn
    have hc := Q_anti hn
    rw [gaussianEnvelope_tail (z.lowerProbability_mem hx)] at hc
    have hh := (div_lt_iff₀ (by linarith [z.sel.2] : 0 < 1-ε)).mp hc
    exact (not_lt_of_ge hy.1) (by simpa only [mul_comm] using hh)
  · by_contra! hn
    have hc := Q_anti hn
    rw [gaussianEnvelope_tail (z.upperProbability_mem hx)] at hc
    have hh := (lt_div_iff₀ (by linarith [z.sel.1] : 0 < 1+ε)).mp hc
    exact (not_lt_of_ge hy.2) (by simpa only [mul_comm] using hh)

theorem Zone.centered_quantile_envelopes (z : Zone n ε t) {P : Measure ℝ} {μ : ℝ}
    (hp : InBand μ ε P) (hx : 0 < x) :
    let τ := cutoff t ε n
    let lower := gaussianEnvelope (1-ε) τ x
    let upper := gaussianEnvelope (1+ε) τ x
    rightQuantile (centeredLaw P μ) τ x ∈ Icc lower upper ∧
      leftQuantile (centeredLaw P μ) τ x ∈ Icc lower upper :=
  ⟨z.quantile_bracket hx (rightQuantile_band (centeredLaw_band hp) z.sel.2 (z.probability_mem hx)),
    z.quantile_bracket hx (leftQuantile_band (centeredLaw_band hp) z.sel.2 (z.probability_mem hx))⟩

end Ranks

end
end V8.RealModel
