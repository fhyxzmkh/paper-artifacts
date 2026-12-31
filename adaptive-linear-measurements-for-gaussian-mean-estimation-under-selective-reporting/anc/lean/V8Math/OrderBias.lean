import V8Math.OrderLp

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ K : ℝ} {f : ℝ → ℝ}

theorem LogLip.gap_mean (hf : LogLip f K) (h : Cut n k τ) :
    |(∫ y, approx k f τ y ∂uniformSample n)-(∫ y, average k f y ∂uniformSample n)| ≤ 6*K/k := by
  have h₁ := (hf.approx_lp h).integrable (by norm_num)
  have h₂ := (hf.average_lp h).integrable (by norm_num)
  have hg := hf.gap_cost h
  have hc := integral_cauchy hg.1 (memLp_const (1:ℝ))
  simp only [one_pow,mul_one,integral_const,probReal_univ,one_smul,sqrt_one] at hc
  rw [← integral_sub h₁ h₂]
  apply hc.trans
  apply sqrt_le_iff.mpr
  have := hf.nn
  exact ⟨by positivity,hg.2.trans_eq (by ring)⟩

theorem LogLip.approx_mean (hf : LogLip f K) (h : Cut n k τ) :
    (∫ y, approx k f τ y ∂uniformSample n) =
      f τ + (∫ x, excess f τ x ∂uniformCoin)/τ := by
  have hh := (hf.excess_lp h.tp h.upper).integrable (by norm_num)
  have hi := sample_mean (n := n) hh
  unfold approx
  rw [integral_add (integrable_const _) (hi.1.div_const _),integral_const,probReal_univ,one_smul,
    integral_div,hi.2,h.size]
  have hn := h.np
  have ht := h.tp
  field_simp

def clippedLog (τ x : ℝ) := log τ-log (min x (2*τ))

theorem log_lip (ht : 0 < τ) : LogLip (clippedLog τ) 1 := by
  refine ⟨zero_le_one,by unfold clippedLog;fun_prop,?_,?_⟩
  · intro x y hx hxy
    exact sub_le_sub_left (log_le_log (lt_min hx (by positivity)) (min_le_min_right _ hxy)) _
  intro x y hx hxy
  have hh := log_le_log hx hxy
  have he : log (min y (2*τ)) ≤ log y :=
    log_le_log (lt_min (hx.trans_le hxy) (by positivity)) (min_le_left _ _)
  unfold clippedLog
  rcases le_total x (2*τ) with h|h
  · rw [min_eq_left h]
    linarith
  rw [min_eq_right h,min_eq_right (h.trans hxy)]
  linarith

theorem clipped_at (ht : 0 < τ) : clippedLog τ τ = 0 := by
  rw [clippedLog,min_eq_left (by linarith : τ ≤ 2*τ),sub_self]

theorem excess_log (ht : 0 < τ) {x : ℝ} (hx : 0 < x) :
    excess (clippedLog τ) τ x = logExcess τ x := by
  have hf := log_lip ht
  rcases le_or_gt x τ with h|h
  · rw [hf.low hx h,clipped_at ht,sub_zero,logExcess,indicator_of_mem
      (show x ∈ Ioc 0 τ from ⟨hx,h⟩),clippedLog,min_eq_left (by linarith : x ≤ 2*τ)]
  rw [hf.high ht h.le,logExcess,indicator_of_notMem (show x ∉ Ioc 0 τ from fun hh => h.not_ge hh.2)]

theorem clipped_mean (h : Cut n k τ) :
    |1-(∫ y, average k (clippedLog τ) y ∂uniformSample n)| ≤ 6/k := by
  have hg := log_lip h.tp
  have he := hg.gap_mean h
  have ht : excess (clippedLog τ) τ =ᵐ[uniformCoin] logExcess τ :=
    coin_interior.mono fun _ hx => excess_log h.tp hx.1
  rwa [hg.approx_mean h,clipped_at h.tp,zero_add,integral_congr_ae ht,logExcess_mean h.tp h.upper,
    div_self h.tp.ne',mul_one] at he

end Ranks

end
end V8.RealModel
