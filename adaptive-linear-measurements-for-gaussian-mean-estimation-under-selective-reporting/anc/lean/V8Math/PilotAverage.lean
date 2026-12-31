import V8Math.PilotPolynomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ} {p b : PilotPoly}

theorem goodLaw_le (hp : PilotBand n ε) (hh : BandShape h) :
    (goodLaw n ε h).real univ ≤ 1 := by
  let _ := hh.prob hp.unit
  have hv := measureReal_mono (μ := pilotLaw n ε h) (subset_univ (pilotGood n ε h))
  rw [probReal_univ] at hv
  simpa only [goodLaw,Measure.real_def,Measure.restrict_apply_univ] using hv

theorem PilotPoly.Covers.int (hc : p.Covers b) (hp : PilotBand n ε) (hh : BandShape h)
    (hr : 0.97 ≤ shapeBias h) :
    Integrable (fun y => p.eval (pilotZ n ε y-1)) (goodLaw n ε h) := by
  let _ := hh.prob hp.unit
  have hm : Measurable p.eval := by unfold PilotPoly.eval;fun_prop
  apply Integrable.of_bound (hm.comp ((pilotZ_meas n ε).sub_const 1)).aestronglyMeasurable
    (b.eval 1.65)
  filter_upwards [ae_restrict_mem (μ := pilotLaw n ε h) (pilotGood_meas n ε h)] with y hy
  exact hc.sup ((pilot_good_range hh hr hy).trans (by norm_num))

theorem PilotPoly.Covers.average (hc : p.Covers b) (hp : PilotBand n ε) (hh : BandShape h)
    (hr : 0.97 ≤ shapeBias h) :
    (∫ y, p.eval (pilotZ n ε y-1) ∂goodLaw n ε h) ≤ b.budget := by
  let _ := hh.prob hp.unit
  let P := goodLaw n ε h
  let d := fun y => pilotZ n ε y-1
  have h₀ : Integrable (fun _ => b.c0) P := integrable_const _
  have h₁ : Integrable (fun y => p.c1*d y) P :=
    (((pilotZ_lp hp hh).integrable (by norm_num)).integrableOn.sub'
      (integrable_const _)).const_mul _
  have hi (j : ℕ) (a : ℝ) : Integrable (fun y => a*|d y|^j) P :=
    (pilot_abs_int hp hh 1 j).integrableOn.const_mul _
  have hl : Integrable (fun y => b.c0+p.c1*d y+b.c2*|d y|^2+b.c3*|d y|^3+
      b.c4*|d y|^4+b.c5*|d y|^5+b.c6*|d y|^6) P :=
    (((((h₀.add h₁).add (hi 2 _)).add (hi 3 _)).add (hi 4 _)).add (hi 5 _)).add (hi 6 _)
  apply (integral_mono (hc.int hp hh hr) hl (fun y => hc.upper (d y))).trans
  rw [integral_seven h₀ h₁ (hi 2 _) (hi 3 _) (hi 4 _) (hi 5 _) (hi 6 _)]
  simp only [integral_const_mul]
  rw [integral_const,smul_eq_mul,budget]
  have hk₀ := mul_le_of_le_one_left (hc.h0.lower.trans hc.h0.upper) (goodLaw_le hp hh)
  have hk₁ := mul_le_mul (hc.h1.upper) (le_refl ((1:ℝ)/10^16)) (by norm_num)
    (hc.h1.lower.trans hc.h1.upper)
  have hlin := (mul_le_mul_of_nonneg_left (pilot_m1 hp hh) hc.h1.lower).trans hk₁
  have hm₂ := mul_le_mul_of_nonneg_left (pilot_m2 hp hh hr) ((abs_nonneg _).trans hc.h2)
  have hm₃ := mul_le_mul_of_nonneg_left (pilot_m3 hp hh hr) ((abs_nonneg _).trans hc.h3)
  have hm₄ := mul_le_mul_of_nonneg_left (pilot_m4 hp hh hr) ((abs_nonneg _).trans hc.h4)
  have hm₅ := mul_le_mul_of_nonneg_left (pilot_m5 hp hh hr) ((abs_nonneg _).trans hc.h5)
  have hm₆ := mul_le_mul_of_nonneg_left (pilot_m6 hp hh hr) ((abs_nonneg _).trans hc.h6)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hk₀ hlin)
    hm₂) hm₃) hm₄) hm₅) hm₆

end
end V8.RealModel
