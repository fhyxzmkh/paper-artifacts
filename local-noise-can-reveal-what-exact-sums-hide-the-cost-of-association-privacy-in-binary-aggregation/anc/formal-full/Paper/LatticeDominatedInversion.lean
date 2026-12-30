import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false

namespace Paper

open MeasureTheory Filter
open scoped Topology

theorem tendsto_integral_norm_difference_of_dominated
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (a b : ℝ → ℝ)
    (hF : ∀ᶠ n in atTop, AEStronglyMeasurable (F n))
    (hG : AEStronglyMeasurable G) (ha : Integrable a) (hb : Integrable b)
    (hFa : ∀ᶠ n in atTop, ∀ᵐ s, ‖F n s‖ ≤ a s)
    (hGb : ∀ᵐ s, ‖G s‖ ≤ b s)
    (hlim : ∀ᵐ s, Tendsto (fun n => F n s) atTop (𝓝 (G s))) :
    Tendsto (fun n => ∫ s, ‖F n s - G s‖) atTop (𝓝 0) := by
  have H := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume) (f := fun _ : ℝ => 0)
    (F := fun n s => ‖F n s - G s‖) (fun s => a s + b s)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun s => ‖F n s-G s‖) := by
    filter_upwards [hF] with n hn
    exact (hn.sub hG).norm
  have hh : ∀ᶠ n in atTop, ∀ᵐ s, ‖‖F n s-G s‖‖ ≤ a s+b s := by
    filter_upwards [hFa] with n hn
    filter_upwards [hn,hGb] with s hs ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add hs ht)
  have hl : ∀ᵐ s, Tendsto (fun n => ‖F n s-G s‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with s hs
    simpa only [sub_self,norm_zero] using (hs.sub (tendsto_const_nhds (x := G s))).norm
  simpa only [integral_zero] using H hm hh (ha.add hb) hl

theorem inverseFourier_pointwise_le_integral_norm (F G : ℝ → ℂ)
    (hF : Integrable F) (hG : Integrable G) (x : ℝ) :
    ‖(∫ s : ℝ, F s * Complex.exp (-(x*s : ℝ)*Complex.I)) -
      (∫ s : ℝ, G s * Complex.exp (-(x*s : ℝ)*Complex.I))‖ ≤
      ∫ s : ℝ, ‖F s - G s‖ := by
  let W (s : ℝ) := Complex.exp (-(x*s : ℝ)*Complex.I)
  have hm : Continuous W := by unfold W; fun_prop
  have hW (s : ℝ) : ‖W s‖ = 1 := by simp [W,Complex.norm_exp,Complex.mul_re]
  have h (p : ℝ → ℂ) (hp : Integrable p) : Integrable (fun s => p s * W s) := by
    apply hp.norm.mono' (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact ae_of_all _ (fun s => by change ‖p s * W s‖ ≤ ‖p s‖; rw [norm_mul,hW,mul_one])
  change ‖(∫ s, F s * W s) - (∫ s, G s * W s)‖ ≤ _
  rw [← integral_sub (h F hF) (h G hG)]
  have hEq (s : ℝ) : F s * W s - G s * W s = (F s - G s)*W s := (sub_mul _ _ _).symm
  simp_rw [hEq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun s => by change ‖(F s - G s) * W s‖ = ‖F s - G s‖; rw [norm_mul,hW,mul_one])

end Paper
