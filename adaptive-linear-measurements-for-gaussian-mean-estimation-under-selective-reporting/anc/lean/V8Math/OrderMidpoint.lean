import V8Math.OrderBandLip

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 120000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n k : ℕ} {τ K : ℝ} {f g : ℝ → ℝ}

/-- Both averages use the same set of uniforms, with a reflection in the second tail. -/
def tailMidpoint (k : ℕ) (f g : ℝ → ℝ) (y : Reports n) : ℝ :=
  (average k f y-average k g (mirror y))/2

def midpointProxy (k : ℕ) (τ : ℝ) (f g : ℝ → ℝ) (y : Reports n) : ℝ :=
  (approx k f τ y-approx k g τ (mirror y))/2

private theorem mirror_integral {A : Reports n → ℝ} (mA : Measurable A) :
    (∫ y, A (mirror y) ∂uniformSample n) = ∫ y, A y ∂uniformSample n :=
  (preserved_integral (mirror_law n) mA).symm

theorem tailMidpoint_lp (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    MemLp (tailMidpoint k f g) 2 (uniformSample n) := by
  have hl := (hg.average_lp h).comp_measurePreserving (mirror_law n)
  change MemLp (fun y => (average k f y-average k g (mirror y))/2) 2 (uniformSample n)
  simp_rw [div_eq_mul_inv]
  exact ((hf.average_lp h).sub hl).mul_const ((2:ℝ)⁻¹)

theorem tailMidpoint_mean (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    (∫ y, tailMidpoint k f g y ∂uniformSample n) = (rankMean n k f-rankMean n k g)/2 := by
  have hi := (hf.average_lp h).integrable one_le_two
  have hj : Integrable (fun y => average k g (mirror y)) (uniformSample n) :=
    ((hg.average_lp h).comp_measurePreserving (mirror_law n)).integrable one_le_two
  unfold tailMidpoint rankMean
  rw [integral_div,integral_sub hi hj,mirror_integral (average_meas n k hg.meas)]

theorem rankMean_mono (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K)
    (hfg : ∀ x, 0 < x → f x ≤ g x) : rankMean n k f ≤ rankMean n k g := by
  apply integral_mono_ae ((hf.average_lp h).integrable one_le_two)
    ((hg.average_lp h).integrable one_le_two)
  filter_upwards [sample_interior n] with y hy
  exact average_mono (fun i => (hy i).1) k hfg

theorem Zone.tailMidpoint_bias {ε t μ : ℝ} (z : Zone n ε t) {P : Measure ℝ}
    (hp : InBand μ ε P) :
    let τ := cutoff t ε n
    let k := ranks t ε
    let f := rightQuantile (centeredLaw P μ) τ
    let g := leftQuantile (centeredLaw P μ) τ
    |∫ y, tailMidpoint k f g y ∂uniformSample n| ≤
      centralWidth (radius ε) t + 1610*radius ε/t^5 := by
  intro τ k f g
  let upper := gaussianEnvelope (1+ε) τ
  let lower := gaussianEnvelope (1-ε) τ
  have hf : LogLip f (6/t) := z.rightQuantile_logLip (centeredLaw_band hp)
  have hg : LogLip g (6/t) := z.leftQuantile_logLip (centeredLaw_band hp)
  have hl : LogLip lower (6/t) := z.lowerEnvelope_logLip
  have hu : LogLip upper (6/t) := z.upperEnvelope_logLip
  have hfl := rankMean_mono z.cut hl hf (fun _ hx => (z.centered_quantile_envelopes hp hx).1.1)
  have hfu := rankMean_mono z.cut hf hu (fun _ hx => (z.centered_quantile_envelopes hp hx).1.2)
  have hgl := rankMean_mono z.cut hl hg (fun _ hx => (z.centered_quantile_envelopes hp hx).2.1)
  have hgu := rankMean_mono z.cut hg hu (fun _ hx => (z.centered_quantile_envelopes hp hx).2.2)
  have hw := (abs_le.mp (z.width_average z.gaussian_endpoints hu hl)).2
  rw [tailMidpoint_mean z.cut hf hg]
  exact abs_le.mpr ⟨by linarith only [hfl,hgu,hw],by linarith only [hfu,hgl,hw]⟩

private theorem integral_half_difference_sq_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ y, ((X y-Y y)/2)^2 ∂μ) ≤
      ((∫ y, X y^2 ∂μ)+(∫ y, Y y^2 ∂μ))/2 := by
  have hi : MemLp (fun y => (X y-Y y)/2) 2 μ := by
    simp_rw [div_eq_mul_inv]
    exact (hX.sub hY).mul_const _
  have hh : ∀ y, ((X y-Y y)/2)^2 ≤ (X y^2+Y y^2)/2 :=
    fun y => by nlinarith only [sq_nonneg (X y+Y y)]
  calc
    _ ≤ ∫ y, (X y^2+Y y^2)/2 ∂μ :=
      integral_mono hi.integrable_sq ((hX.integrable_sq.add hY.integrable_sq).div_const _) hh
    _ = _ := by rw [integral_div,integral_add hX.integrable_sq hY.integrable_sq]

theorem midpointProxy_cost (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    (∫ y, (midpointProxy k τ f g y-tailMidpoint k f g y)^2 ∂uniformSample n) ≤
      36*(K/k)^2 := by
  let F := fun y : Reports n => approx k f τ y-average k f y
  let G := fun y : Reports n => approx k g τ y-average k g y
  have hF := hf.gap_cost h
  have hG := hg.gap_cost h
  have mi : Measurable G := (approx_meas n k τ hg.meas).sub (average_meas n k hg.meas)
  have ha (r s u v : ℝ) : (r-s)/2-(u-v)/2 = ((r-u)-(s-v))/2 := by ring
  have he (y : Reports n) : midpointProxy k τ f g y-tailMidpoint k f g y =
      (F y-G (mirror y))/2 := ha _ _ _ _
  simp_rw [he]
  have hh := integral_half_difference_sq_le hF.1 (hG.1.comp_measurePreserving (mirror_law n))
  apply hh.trans
  have hx := mirror_integral (mi.pow_const (2:ℕ))
  change ((∫ y, F y ^ 2 ∂uniformSample n) +
    (∫ y, G (mirror y) ^ 2 ∂uniformSample n))/2 ≤ 36*(K/k)^2
  rw [hx]
  have hF' : (∫ y, F y^2 ∂uniformSample n) ≤ (K/k)^2*36 := hF.2
  have hG' : (∫ y, G y^2 ∂uniformSample n) ≤ (K/k)^2*36 := hG.2
  linarith only [hF',hG']

end Ranks
end
end V8.RealModel

