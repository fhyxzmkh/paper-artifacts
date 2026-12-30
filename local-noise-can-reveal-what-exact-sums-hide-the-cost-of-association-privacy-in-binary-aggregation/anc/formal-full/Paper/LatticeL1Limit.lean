import Paper.LatticeCenterLimit
import Paper.LatticeDominatedInversion

set_option autoImplicit false

namespace Paper

open MeasureTheory Filter
open scoped Topology

noncomputable def cutoffCenteredSignPhi (n : ℕ) (m : Fin n → ℝ) (s : ℝ) : ℂ :=
  if |s| ≤ Real.pi * Real.sqrt n / 2 then centeredIndependentSignPhi n m s else 0

theorem continuous_centeredIndependentSignPhi (n : ℕ) (m : Fin n → ℝ) :
    Continuous (centeredIndependentSignPhi n m) := by
  have hb (t x : ℝ) : biasedSignCharacteristic t x =
      (Real.cos x : ℂ) + ((t * Real.sin x : ℝ) : ℂ) * Complex.I := by
    unfold biasedSignCharacteristic
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin]
  unfold centeredIndependentSignPhi
  simp_rw [hb]
  fun_prop

theorem measurable_cutoffCenteredSignPhi (n : ℕ) (m : Fin n → ℝ) :
    Measurable (cutoffCenteredSignPhi n m) := by
  unfold cutoffCenteredSignPhi
  exact (continuous_centeredIndependentSignPhi n m).measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

theorem cutoffCenteredSignPhi_norm_dominated {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1/2) (s : ℝ) :
    ‖cutoffCenteredSignPhi n m s‖ ≤ Real.exp (-s^2/Real.pi^2) := by
  unfold cutoffCenteredSignPhi
  split
  next hs =>
    unfold centeredIndependentSignPhi
    rw [norm_mul, Complex.norm_exp]
    have he : (-((s/Real.sqrt n*(∑ i, m i) : ℝ) : ℂ)*Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [he, Real.exp_zero, mul_one]
    exact biasedSign_product_fourier_dominance hn m hm hs
  next _ => simpa only [norm_zero] using Real.exp_nonneg (-s^2/Real.pi^2)

theorem cutoffCenteredSignPhi_L1_tendsto_zero {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) :
    Tendsto (fun j => ∫ s : ℝ, ‖cutoffCenteredSignPhi (n j) (m j) s - (Real.exp (-s^2/2) : ℂ)‖)
      atTop (𝓝 0) := by
  let G (s : ℝ) : ℂ := Real.exp (-s^2/2)
  have hG : Continuous G := by unfold G; fun_prop
  have hA : Integrable (fun s : ℝ => Real.exp (-s^2/Real.pi^2)) := by
    convert (integrable_exp_neg_mul_sq (b := (Real.pi^2)⁻¹) (by positivity)) using 2 with x
    ring
  have hB : Integrable (fun s : ℝ => Real.exp (-s^2/2)) := by
    convert (integrable_exp_neg_mul_sq (b := (1 : ℝ)/2) (by norm_num)) using 2 with x
    ring
  have hE : ∀ᶠ j in atTop, ∀ᵐ s : ℝ, ‖cutoffCenteredSignPhi (n j) (m j) s‖ ≤
      Real.exp (-s^2/Real.pi^2) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hu.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with j hj huj
    exact ae_of_all _ (cutoffCenteredSignPhi_norm_dominated hj _ (fun i => (hM j i).trans huj.le))
  have hN : Tendsto (fun j => Real.sqrt (n j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hL (s : ℝ) : Tendsto (fun j => cutoffCenteredSignPhi (n j) (m j) s) atTop (𝓝 (G s)) := by
    refine (tendsto_centeredIndependentSignPhi m u hn hu hM s).congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (2*|s|/Real.pi))] with j hj
    have h := (div_le_iff₀ Real.pi_pos).mp hj
    have hh : |s| ≤ Real.pi * Real.sqrt (n j : ℝ)/2 := by linarith only [h]
    exact (ite_eq_left hh).symm
  exact tendsto_integral_norm_difference_of_dominated _ G _ _
    (Eventually.of_forall (fun j => (measurable_cutoffCenteredSignPhi (n j) (m j)).aestronglyMeasurable))
    hG.aestronglyMeasurable hA hB hE
    (ae_of_all _ (fun s => by
      change ‖((Real.exp (-s^2/2) : ℝ) : ℂ)‖ ≤ Real.exp (-s^2/2)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]))
    (ae_of_all _ hL)

end Paper
