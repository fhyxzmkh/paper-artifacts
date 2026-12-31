import V8Math.OrderBand

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ} {ε t : ℝ}

theorem Zone.weightedProbability_mem (z : Zone n ε t) {w x : ℝ} (hw : 1-ε ≤ w) (hx : 0 < x) :
    clippedProbability (cutoff t ε n) x/w ∈ Ioo (0:ℝ) 1 := by
  have hm : 0 < 1-ε := by linarith [z.sel.2]
  have hv := (z.probability_mem hx).1
  exact ⟨div_pos hv (hm.trans_le hw),
    (div_le_div_of_nonneg_left hv.le hm hw).trans_lt (z.lowerProbability_mem hx).2⟩

theorem Zone.envelope_level (z : Zone n ε t) {w x : ℝ} (hw : 1-ε ≤ w)
    (hx : 0 < x) (hxt : x ≤ cutoff t ε n) :
    level t (gaussianEnvelope w (cutoff t ε n) x) =
      offset t ε n + log w - log (normalizer ε) + log (cutoff t ε n/x) := by
  have hn : 0 < normalizer ε := Real.sqrt_pos.mpr (by nlinarith [z.sel.1,z.sel.2])
  have hw0 : 0 < w := by linarith [z.sel.2]
  have hc : clippedProbability (cutoff t ε n) x = x :=
    min_eq_left (by linarith [hxt,z.tau_pos])
  have hq := gaussianEnvelope_tail (z.weightedProbability_mem hw hx)
  rw [hc] at hq
  unfold level offset
  rw [hq,log_div hx.ne' hw0.ne',log_div (mul_pos hn (Q_pos t)).ne' z.tau_pos.ne',
    log_mul hn.ne' (Q_pos t).ne',log_div z.tau_pos.ne' hx.ne']
  ring

theorem Zone.envelope_base (z : Zone n ε t) {w : ℝ} (hw : w ∈ Icc (1-ε) (1+ε)) :
    |offset t ε n + log w - log (normalizer ε)| ≤ 1 := by
  have hm : 0 < 1-ε := by linarith [z.sel.2]
  have hp : 0 < 1+ε := by linarith [z.sel.1]
  have hn : 0 ≤ 1-ε^2 := by nlinarith [z.sel.1,z.sel.2]
  have hlo := log_le_log hm hw.1
  have hhi := log_le_log (hm.trans_le hw.1) hw.2
  have hc : log (normalizer ε) = (log (1+ε)+log (1-ε))/2 := by
    rw [normalizer,log_sqrt hn,show 1-ε^2 = (1+ε)*(1-ε) by ring,log_mul hp.ne' hm.ne']
  have hA : radius ε = (log (1+ε)-log (1-ε))/2 := by
    unfold radius
    rw [log_div hp.ne' hm.ne']
  have hsmall : 4/t^2 ≤ 1/4 := by
    rw [div_le_iff₀ (sq_pos_of_pos z.tp)]
    nlinarith [z.big]
  have hβ : -(1/4:ℝ) ≤ offset t ε n := by
    have hh := z.shift.1
    rw [neg_div] at hh
    linarith only [hsmall,hh]
  rw [abs_le,hc]
  constructor <;> linarith only [hlo,hhi,hA,z.au,hβ,z.shift.2]

theorem quantile_increment_error {s h M : ℝ} (ht : 4 ≤ t) (hs : |s| ≤ 1)
    (hh : 0 ≤ h) (hM : h ≤ M) :
    |t*(quantile t (s+h)-quantile t s)-h| ≤
      (2+M+100*(1+(1+M)^2))*h/t^2 := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have ht0 : 0 < t := by linarith
  have hslo := (abs_le.mp hs).1
  have hshi := (abs_le.mp hs).2
  have hslt : s < s+h := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (quantile t) (fun u => R (quantile t u)) hslt
    (fun u hu => (dquantile ht (by linarith [hu.1] : -2 ≤ u)).continuousAt.continuousWithinAt)
    (fun u hu => dquantile ht (by linarith [hu.1]))
  have hcL : -2 ≤ c := by linarith [hc.1]
  have hcs := quantile_expansion ht hcL
  rw [(dquantile ht hcL).deriv] at hcs
  have habs : |c| ≤ 1+M := abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hsum : |1+c| ≤ 2+M := by
    apply (abs_add_le _ _).trans
    rw [abs_one]
    linarith only [habs]
  have hsq : c^2 ≤ (1+M)^2 := by
    apply sq_le_sq.mpr
    rwa [abs_of_nonneg (by linarith : 0 ≤ 1+M)]
  have hder : |t * R (quantile t c)-1| ≤ (2+M+100*(1+(1+M)^2))/t^2 := by
    have ha : t*R (quantile t c)-1 =
        t*(R (quantile t c)-(1/t-(1+c)/t^3))-(1+c)/t^2 := by
      field_simp
      ring
    rw [ha]
    apply (show |t*(R (quantile t c)-(1/t-(1+c)/t^3))-(1+c)/t^2| ≤
        |t*(R (quantile t c)-(1/t-(1+c)/t^3))|+|(1+c)/t^2| by
      have htri := abs_add_le (t*(R (quantile t c)-(1/t-(1+c)/t^3))) (-((1+c)/t^2))
      rw [← sub_eq_add_neg,abs_neg] at htri
      exact htri).trans
    rw [abs_mul,abs_of_pos ht0,abs_div,abs_of_nonneg (sq_nonneg t)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hcs ht0.le)
      (div_le_div_of_nonneg_right hsum (sq_nonneg t))).trans ?_
    rw [show t*(100*(1+c^2)/t^5) = (100*(1+c^2)/t^2)/t^2 by field_simp]
    have hts : 1 ≤ t^2 := (by norm_num : (1:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num) ht 2)
    have hsmall := div_le_self (by positivity : 0 ≤ 100*(1+c^2)/t^2) hts
    apply (add_le_add hsmall (le_refl ((2+M)/t^2))).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    linarith only [hsq]
  have hd := (eq_div_iff (by linarith : s+h-s ≠ 0)).mp he
  rw [show s+h-s = h by ring] at hd
  rw [show quantile t (s+h)-quantile t s = h*R (quantile t c) by simpa only [mul_comm] using hd.symm,
    show t*(h*R (quantile t c))-h = h*(t*R (quantile t c)-1) by ring,
    abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hder hh.le).trans_eq (by ring)

theorem Zone.gaussian_increment (z : Zone n ε t) {w x M : ℝ} (hw : w ∈ Icc (1-ε) (1+ε))
    (hx : 0 < x) (hxt : x ≤ cutoff t ε n) (hM : log (cutoff t ε n/x) ≤ M) :
    |t*(gaussianEnvelope w (cutoff t ε n) x -
        gaussianEnvelope w (cutoff t ε n) (cutoff t ε n)) - log (cutoff t ε n/x)| ≤
      (2+M+100*(1+(1+M)^2))*log (cutoff t ε n/x)/t^2 := by
  let s := offset t ε n + log w - log (normalizer ε)
  let h := log (cutoff t ε n/x)
  have ht : 4 ≤ t := by linarith [z.big]
  have hs : |s| ≤ 1 := z.envelope_base hw
  have hh : 0 ≤ h := log_nonneg ((one_le_div hx).mpr hxt)
  have hq1 : gaussianEnvelope w (cutoff t ε n) x = quantile t (s+h) := by
    apply (level_mono t).injective
    rw [z.envelope_level hw.1 hx hxt,(quantile_spec ht (by linarith [(abs_le.mp hs).1] : -3 ≤ s+h)).1]
  have hq0 : gaussianEnvelope w (cutoff t ε n) (cutoff t ε n) = quantile t s := by
    apply (level_mono t).injective
    rw [z.envelope_level hw.1 z.tau_pos le_rfl,
      (quantile_spec ht (by linarith [(abs_le.mp hs).1] : -3 ≤ s)).1,
      div_self z.tau_pos.ne',log_one,add_zero]
  rw [hq1,hq0]
  exact quantile_increment_error ht hs hh hM

end Ranks
end
end V8.RealModel
