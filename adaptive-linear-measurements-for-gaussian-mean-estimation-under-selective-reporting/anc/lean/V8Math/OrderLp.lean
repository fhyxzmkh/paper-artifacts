import V8Math.OrderProxy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ K : ℝ} {f : ℝ → ℝ}

theorem average_meas (n k : ℕ) (mf : Measurable f) :
    Measurable (average (n := n) k f) :=
  (Finset.measurable_fun_sum _ (fun i _ => (mf.comp (order_meas i)).const_mul
    (entry k i))).div_const _

theorem excess_meas (τ : ℝ) (mf : Measurable f) : Measurable (excess f τ) :=
  (mf.sub_const _).max measurable_const

theorem approx_meas (n k : ℕ) (τ : ℝ) (mf : Measurable f) :
    Measurable (approx (n := n) k f τ) :=
  ((Finset.measurable_fun_sum _ (fun i _ => (excess_meas τ mf).comp
    (measurable_pi_apply i))).div_const _).const_add _

theorem LogLip.excess_lp (hf : LogLip f K) (ht : 0 < τ) (hu : τ ≤ 1) :
    MemLp (excess f τ) 2 uniformCoin := by
  have hi := (memLp_two_iff_integrable_sq (logExcess_meas τ).aestronglyMeasurable).mpr
    (logExcess_sq ht hu).1
  apply (hi.const_mul K).mono (excess_meas τ hf.meas).aestronglyMeasurable
  filter_upwards [coin_interior] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ excess f τ x from le_max_right _ _),
    Real.norm_eq_abs]
  exact (hf.truncate hx.1 ht).trans (le_abs_self _)

theorem LogLip.approx_lp (hf : LogLip f K) (h : Cut n k τ) :
    MemLp (approx k f τ) 2 (uniformSample n) := by
  have he := hf.excess_lp h.tp h.upper
  have hg : MemLp (sampleSum (excess f τ)) 2 (uniformSample n) :=
    memLp_finsetSum _ fun i _ => copy_lp he i
  unfold approx
  simp_rw [div_eq_inv_mul]
  exact (memLp_const (f τ)).add (hg.const_mul _)

theorem LogLip.gap_cost (hf : LogLip f K) (h : Cut n k τ) :
    MemLp (fun y => approx k f τ y-average k f y) 2 (uniformSample n) ∧
    (∫ y, (approx k f τ y-average k f y)^2 ∂uniformSample n) ≤ (K/k)^2*36 := by
  have hm : Measurable (fun y : Reports n => approx k f τ y-average k f y) :=
    (approx_meas n k τ hf.meas).sub (average_meas n k hf.meas)
  have hi := h.proxy_int.const_mul ((K/k)^2)
  have he : ∀ᵐ y ∂uniformSample n, (approx k f τ y-average k f y)^2 ≤ (K/k)^2*h.proxyError y^2 :=
    (sample_interior n).mono fun _ hy => hf.gap_sq h (fun j => (hy j).1)
  have hg : Integrable (fun y => (approx k f τ y-average k f y)^2) (uniformSample n) := by
    apply hi.mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [he] with y hy
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hg,?_⟩
  apply (integral_mono_ae hg hi he).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.proxy_second (sq_nonneg _)

theorem LogLip.average_lp (hf : LogLip f K) (h : Cut n k τ) :
    MemLp (average k f) 2 (uniformSample n) := by
  have hi := (hf.approx_lp h).sub (hf.gap_cost h).1
  simpa only [← Pi.sub_def,sub_sub_cancel] using hi

end Ranks

end
end V8.RealModel
