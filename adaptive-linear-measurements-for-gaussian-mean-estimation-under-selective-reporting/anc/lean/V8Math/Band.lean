import V8Math.GaussianScore
import V8Math.PoissonBinomial

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- Equation (band). Equality of measures includes the normalization of the density. -/
def InBand (μ ε : ℝ) (p : Measure ℝ) : Prop :=
  IsProbabilityMeasure p ∧ ∃ w : ℝ → ℝ, Measurable w ∧
    (∀ᵐ y ∂gaussianReal μ 1, w y ∈ Icc (1-ε) (1+ε)) ∧
    p = (gaussianReal μ 1).withDensity (fun y => ENNReal.ofReal (w y))

theorem gaussian_in_band (μ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    InBand μ ε (gaussianReal μ 1) := by
  refine ⟨inferInstance,fun _ => 1,measurable_const,?_,?_⟩
  · exact ae_of_all _ (fun _ => ⟨by linarith,by linarith⟩)
  · simp

/-- Transfer the a.e. density constraints to arbitrary measurable events. -/
theorem band_event {μ ε : ℝ} {p : Measure ℝ} (he : ε ≤ 1/2)
    (hp : InBand μ ε p) {s : Set ℝ} (hs : MeasurableSet s) :
    p.real s ∈ Icc ((1-ε)*(gaussianReal μ 1).real s) ((1+ε)*(gaussianReal μ 1).real s) := by
  obtain ⟨_,w,mw,hw,rfl⟩ := hp
  have hw' := ae_restrict_of_ae (s:=s) hw
  have nn : 0 ≤ᵐ[(gaussianReal μ 1).restrict s] w :=
    hw'.mono fun y hy => le_trans (by linarith : 0 ≤ 1-ε) hy.1
  have iw : Integrable w ((gaussianReal μ 1).restrict s) := by
    apply Integrable.of_bound mw.aestronglyMeasurable (1+ε)
    filter_upwards [hw',nn] with y hy hy0
    rw [Real.norm_eq_abs,abs_of_nonneg hy0]
    exact hy.2
  rw [Measure.real_def (Measure.withDensity _ _),withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal iw nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae nn)]
  have h₁ := integral_mono_ae (integrable_const (1-ε)) iw (hw'.mono fun _ h => h.1)
  have h₂ := integral_mono_ae iw (integrable_const (1+ε)) (hw'.mono fun _ h => h.2)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem band_rate {μ ε : ℝ} (he : ε ≤ 1/2) (mY : ∀ i, Measurable (Y i))
    (hb : ∀ i, InBand μ ε (P.map (Y i))) (t : ℝ) :
    rate P Y t ∈ Icc ((1-ε)*(n*Q (t-μ))) ((1+ε)*(n*Q (t-μ))) := by
  have h (i : Fin n) : prob P Y t i ∈ Icc ((1-ε)*Q (t-μ)) ((1+ε)*Q (t-μ)) := by
    have hh := band_event he (hb i) (measurableSet_Ioi (a:=t))
    rw [real_tail,Measure.real_def,Measure.map_apply (mY i) measurableSet_Ioi] at hh
    exact hh
  constructor
  · calc
      _ = ∑ _i : Fin n, (1-ε)*Q (t-μ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h i).1
  · calc
      _ ≤ ∑ _i : Fin n, (1+ε)*Q (t-μ) := Finset.sum_le_sum fun i _ => (h i).2
      _ = _ := by simp; ring

end
end V8.RealModel
