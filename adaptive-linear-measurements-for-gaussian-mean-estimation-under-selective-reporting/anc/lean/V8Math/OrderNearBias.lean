import V8Math.OrderDeficit
import V8Math.OrderCompactMoments
import V8Math.OrderGaussianIncrement
import V8Math.OrderBandLip

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section
namespace Ranks

private theorem scaled_gap_bound {n k : ℕ} {τ t ζ : ℝ} {f g : ℝ → ℝ}
    (h : Cut n k τ) (ht : 0 < t) (hf : LogLip f (6/t)) (hg : LogLip g (6/t))
    (hfg : ∀ y, 0 < y → f y ≤ g y) {a x ρ σ : ℝ}
    (ha : 0 < a) (hx : x ∈ Icc (a*τ) τ)
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hσ : σ < 1) (hlog : 6*(-log ρ) ≤ ζ)
    (hgap : t*(rankMean n k g-rankMean n k f) ≤ ((1-σ)*(σ-ρ)*a)*ζ) :
    t*(g x-f x) ≤ 2*ζ := by
  let C := (1-σ)*(σ-ρ)*a
  let L := g x-f x-(6/t)*(-log ρ)
  have hC : 0 < C := mul_pos (mul_pos (sub_pos.mpr hσ) (sub_pos.mpr hρσ)) ha
  have hmul := rankMean_gap_compact h hf hg hfg ha hx hρ hρσ hσ
  have hmax : t*max L 0 ≤ ζ := (mul_le_mul_iff_of_pos_left hC).mp (calc
    C*(t*max L 0) = t*(C*max L 0) := by ring
    _ ≤ t*(rankMean n k g-rankMean n k f) := mul_le_mul_of_nonneg_left hmul ht.le
    _ ≤ C*ζ := hgap)
  have hL := (mul_le_mul_of_nonneg_left (le_max_left L 0) ht.le).trans hmax
  have he : t*L = t*(g x-f x)-6*(-log ρ) := by
    dsimp [L]
    field_simp
  linarith only [hL,he,hlog]

/-- Compact-range comparison once the rank-average deficit to an envelope is small. -/
theorem scaled_excess_close {n k : ℕ} {τ t ζ : ℝ} {f g : ℝ → ℝ}
    (h : Cut n k τ) (ht : 0 < t) (hf : LogLip f (6/t)) (hg : LogLip g (6/t))
    (horder : (∀ x, 0 < x → f x ≤ g x) ∨ (∀ x, 0 < x → g x ≤ f x))
    {a ρ σ : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hσ : σ < 1) (hlog : 6*(-log ρ) ≤ ζ)
    (hgap : t*|rankMean n k g-rankMean n k f| ≤ ((1-σ)*(σ-ρ)*a)*ζ)
    (href : ∀ x ∈ Icc (a*τ) τ, |t*(g x-g τ)-(log τ-log x)| ≤ ζ) :
    ∀ x ∈ Ioc (a*τ) τ, |t*excess f τ x-logExcess τ x| ≤ 5*ζ := by
  have hcomp {u : ℝ} (hu : u ∈ Icc (a*τ) τ) : t*|f u-g u| ≤ 2*ζ := by
    have hu0 := (mul_pos ha.1 h.tp).trans_le hu.1
    rcases horder with hfg | hgf
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hfg u hu0))]
      apply scaled_gap_bound h ht hf hg hfg ha.1 hu hρ hρσ hσ hlog
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans hgap
    · rw [abs_of_nonneg (sub_nonneg.mpr (hgf u hu0))]
      apply scaled_gap_bound h ht hg hf hgf ha.1 hu hρ hρσ hσ hlog
      rw [abs_sub_comm] at hgap
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans hgap
  intro x hx
  have hx0 := (mul_pos ha.1 h.tp).trans hx.1
  have hc := hcomp (show x ∈ Icc (a*τ) τ from ⟨hx.1.le,hx.2⟩)
  have hd := hcomp (show τ ∈ Icc (a*τ) τ from ⟨mul_le_of_le_one_left h.tp.le ha.2,le_rfl⟩)
  rw [hf.low hx0 hx.2,logExcess,indicator_of_mem (show x ∈ Ioc 0 τ from ⟨hx0,hx.2⟩)]
  calc
    _ ≤ |t*(f x-f τ)-t*(g x-g τ)| + |t*(g x-g τ)-(log τ-log x)| :=
      abs_sub_le _ _ _
    _ ≤ 4*ζ+ζ := by
      apply add_le_add _ (href x ⟨hx.1.le,hx.2⟩)
      rw [show t*(f x-f τ)-t*(g x-g τ) = t*((f x-g x)-(f τ-g τ)) by ring,
        abs_mul,abs_of_pos ht]
      have he := mul_le_mul_of_nonneg_left (abs_sub (f x-g x) (f τ-g τ)) ht.le
      linarith only [he,hc,hd]
    _ = _ := by ring

private theorem exp_tail_choose {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ M : ℝ, 1 ≤ M ∧ 36*exp (-M)*(2+2*M+M^2) ≤ ξ/2 := by
  have h0 : Tendsto (fun M : ℝ => exp (-M)) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 : Tendsto (fun M : ℝ => M*exp (-M)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have ha := (((h0.const_mul 2).add (h1.const_mul 2)).add h2).const_mul (36:ℝ)
  simp only [mul_zero,add_zero] at ha
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds (by linarith : 0 < ξ/2)))
  let M := max M₀ 1
  refine ⟨M,le_max_right _ _,?_⟩
  have hm := hM₀ M (le_max_left _ _)
  change 36*(2*exp (-M)+2*(M*exp (-M))+M^2*exp (-M)) < ξ/2 at hm
  linarith only [hm,show 36*(2*exp (-M)+2*(M*exp (-M))+M^2*exp (-M)) =
    36*exp (-M)*(2+2*M+M^2) by ring]

theorem excess_near_envelope_uniform {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∃ T : ℝ, ∀ {n : ℕ} {ε t : ℝ} (_z : Zone n ε t), T ≤ t →
      ∀ {w : ℝ}, w ∈ Icc (1-ε) (1+ε) → ∀ {f : ℝ → ℝ}, LogLip f (6/t) →
        let τ := cutoff t ε n
        let g := gaussianEnvelope w τ
        ((∀ x, 0 < x → f x ≤ g x) ∨ (∀ x, 0 < x → g x ≤ f x)) →
        t*|rankMean n (ranks t ε) g-rankMean n (ranks t ε) f| ≤ η →
        (∫ x, (t*excess f τ x)^2 ∂uniformCoin) ≤ (2+ξ)*τ := by
  obtain ⟨M,hM,htail⟩ := exp_tail_choose hξ
  let a := exp (-M)
  let ζ := min (1/5) (ξ/30)
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  let ρ := exp (-ζ/6)
  let σ := (1+ρ)/2
  have hρ : 0 < ρ := exp_pos _
  have hρ1 : ρ < 1 := exp_lt_one_iff.mpr (by linarith)
  have hρσ : ρ < σ := by dsimp [σ]; linarith
  have hσ : σ < 1 := by dsimp [σ]; linarith
  have hlog : 6*(-log ρ) ≤ ζ := by dsimp [ρ]; rw [log_exp]; ring_nf; rfl
  let η := (1-σ)*(σ-ρ)*a*ζ
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,exp_le_one_iff.mpr (by linarith)⟩
  have hη : 0 < η := mul_pos (mul_pos (mul_pos (sub_pos.mpr hσ) (sub_pos.mpr hρσ)) ha.1) hζ
  let D := (2+M+100*(1+(1+M)^2))*M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨η,hη,1+D/ζ,?_⟩
  intro n ε t z ht w hw f hf τ g horder hgap
  have hg : LogLip g (6/t) := z.gaussianEnvelope_logLip hw
    (fun x hx => z.weightedProbability_mem hw.1 hx)
  have hτ : 0 < τ := z.tau_pos
  have hs : 0 < a*τ := mul_pos ha.1 hτ
  have hst : a*τ ≤ τ := mul_le_of_le_one_left hτ.le ha.2
  have hA : log a = -M := log_exp _
  have hDsmall : D/t^2 ≤ ζ := by
    have hT : 1 ≤ t := le_trans (le_add_of_nonneg_right (div_nonneg hD hζ.le)) ht
    have ht' : t ≤ t^2 := by nlinarith only [mul_nonneg z.tp.le (sub_nonneg.mpr hT)]
    rw [div_le_iff₀ (sq_pos_of_pos z.tp)]
    have hb : D/ζ ≤ t^2 := (show D/ζ ≤ t by linarith only [ht]).trans ht'
    simpa only [mul_comm] using (div_le_iff₀ hζ).mp hb
  have href (x : ℝ) (hx : x ∈ Icc (a*τ) τ) :
      |t*(g x-g τ)-(log τ-log x)| ≤ ζ := by
    have hx0 := hs.trans_le hx.1
    have hxlog := log_le_log hs hx.1
    rw [Real.log_mul ha.1.ne' hτ.ne',hA] at hxlog
    have hM' : log (τ/x) ≤ M := by
      rw [Real.log_div hτ.ne' hx0.ne']
      linarith only [hxlog]
    have hi := z.gaussian_increment hw hx0 hx.2 hM'
    have hEq : log (τ/x) = log τ-log x := Real.log_div hτ.ne' hx0.ne'
    rw [← hEq]
    apply hi.trans
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by positivity))
      (sq_nonneg t)).trans hDsmall
  have hclose := scaled_excess_close z.cut z.tp hf hg horder ha hρ hρσ hσ hlog hgap href
  have hfin := normalized_excess_second_le hf z.tp hs hst z.cut.upper (by positivity) hclose
  apply hfin.trans
  have hz1 : ζ ≤ 1/5 := min_le_left _ _
  have hz2 : ζ ≤ ξ/30 := min_le_right _ _
  have hn : 2+2*(5*ζ)+(5*ζ)^2 ≤ 2+ξ/2 := by
    nlinarith only [hz2,mul_nonneg hζ.le (sub_nonneg.mpr hz1)]
  have hp := mul_le_mul_of_nonneg_right hn hτ.le
  have hd := mul_le_mul_of_nonneg_right htail hτ.le
  rw [Real.log_mul ha.1.ne' hτ.ne',hA,show log τ-(-M+log τ)=M by ring]
  change τ*(2+2*(5*ζ)+(5*ζ)^2)+36*(a*τ)*(2+2*M+M^2) ≤ (2+ξ)*τ
  nlinarith only [hp,hd]

end Ranks
end
end V8.RealModel

