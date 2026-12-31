import V8Math.CoarsePair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def groupDensity (ε : ℝ) (h : ℝ → ℝ) (z : ℝ) :=
  fullWeight (tiltTranslate (upperShift ε z) (pairMarginal (shapeWeight ε h)))

theorem coarse_shift {ε z : ℝ} (hp : 0 < ε) (hz : |z| ≤ 2.6) :
    |capBiasUnit*ε*z| ≤ 2.08*ε := by
  rw [abs_mul,abs_mul,abs_of_pos biasUnit_pos,abs_of_pos hp]
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_right biasUnit_upper hp.le)
      hz (abs_nonneg _) (by positivity),hp]

theorem groupDensity_rms {h : ℝ → ℝ} {ε z : ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) (hz : |z| ≤ 2.6) :
    RmsBound groupG (fun p => groupDensity ε h z p-1) (11.5*ε) ∧
    RmsBound groupG (groupDensity ε h z) 1.07 := by
  have hu : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,le_trans he.2 (by norm_num)⟩
  let s := upperShift ε z
  let w := pairMarginal (shapeWeight ε h)
  let G := fullWeight (shiftLikelihood s)
  let W := fullWeight (fun x => w (x-s))
  have mg : Measurable G := fullWeight_meas (shiftLikelihood_meas s)
  have mw : Measurable W :=
    fullWeight_meas ((shape_pair_density hh hu).1.comp (measurable_id.sub_const s))
  have hg (p : Group3) : 0 ≤ G p := by
    unfold G fullWeight tripleOuter pairOuter shiftLikelihood
    positivity
  have hw (p : Group3) : W p ∈ Icc ((1-ε)^6) ((1+ε)^6) :=
    fullWeight_range (w := fun x => w (x-s)) (fun _ => pairMarginal_range hh hu _) p
  have hl : MemLp G 2 groupG :=
    external_lp (shiftLikelihood_lp s) (external_lp (shiftLikelihood_lp s) (shiftLikelihood_lp s))
  have hi : (∫ p, G p ∂groupG) = 1 := by
    have hm : (∫ x, shiftLikelihood s x ∂standardG) = 1 := (standardG_tilt s).2
    unfold G
    rw [fullWeight_mean,hm,one_pow]
  have eq : groupDensity ε h z = (fun p => G p*W p) := by
    funext p
    unfold G W w s groupDensity fullWeight tripleOuter pairOuter tiltTranslate
    ring
  have h₁ := six_likelihood he mg mw hg hw hl hi (fullWeight_shift (upperShift_eq ε z))
  have h₂ := coarse_exponents he hp (coarse_shift hp hz)
  rw [eq]
  exact ⟨h₁.1.relax h₂.1.le,h₁.2.relax h₂.2.le⟩

theorem squareT_rms : rms groupG (fun p => groupT p^2) ≤ 0.5 := by
  have h := groupT_centered_norm
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<0.355),mean_sq_center groupT_lp.square,
    groupT_second] at h
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  have hi : 0 ≤ capInfo := le_trans (by norm_num) capInfo_bounds.1.le
  linarith only [h,pow_le_pow_left₀ hi capInfo_bounds.2.le 2]

theorem coarse_moments {h : ℝ → ℝ} {ε z : ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) (hz : |z| ≤ 2.6) :
    |actualA ε h z| ≤ 4.5 ∧ |actualB ε h z| < 1 := by
  have hu : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,le_trans he.2 (by norm_num)⟩
  obtain ⟨ha,hb⟩ := groupDensity_rms hh he hp hz
  constructor
  · rw [actualA,actualMoment_integral hh hu (shape_pair_density hh hu),abs_div,
      abs_of_pos hp,div_le_iff₀ hp]
    simp only [pow_one]
    have eq : (∫ p, groupT p*(groupDensity ε h z p-1) ∂groupG) =
        ∫ p, groupT p*groupDensity ε h z p ∂groupG := by
      simp only [mul_sub,mul_one]
      rw [integral_sub (f := fun p => groupT p*groupDensity ε h z p) (groupT_lp.second.integrable_mul hb.lp)
        (groupT_lp.second.integrable (by norm_num)),groupT_mean,sub_zero]
    have hv := integral_cauchy groupT_lp.second ha.lp
    rw [eq] at hv
    exact hv.trans ((mul_le_mul groupT_rms ha.bound (rms_nonneg _ _) (by norm_num)).trans
      (by linarith only [hp]))
  · rw [actualB,actualMoment_integral hh hu (shape_pair_density hh hu)]
    exact lt_of_le_of_lt (integral_cauchy groupT_lp.square hb.lp)
      (lt_of_le_of_lt (mul_le_mul squareT_rms hb.bound (rms_nonneg _ _) (by norm_num))
        (by norm_num))

end
end V8.RealModel
