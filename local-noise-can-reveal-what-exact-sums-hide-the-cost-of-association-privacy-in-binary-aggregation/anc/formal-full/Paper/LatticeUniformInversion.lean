import Paper.LatticeGaussianInverse
import Paper.LatticeL1Limit
import Paper.LatticeSignInversion

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper

open MeasureTheory Filter
open scoped Topology

theorem continuous_standardNormalDensity : Continuous standardNormalDensity := by
  unfold standardNormalDensity
  fun_prop

theorem integrable_standardNormalDensity : Integrable standardNormalDensity := by
  unfold standardNormalDensity
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)/2) (by norm_num)
  convert h.div_const (Real.sqrt (2*Real.pi)) using 2 with s
  congr 2
  ring

theorem integral_standardNormalDensity : ∫ s, standardNormalDensity s = 1 := by
  unfold standardNormalDensity
  rw [integral_div]
  have h := integral_gaussian (b := (1 : ℝ)/2)
  rw [show (fun s : ℝ => Real.exp (-s^2/2)) = (fun s : ℝ => Real.exp (-((1 : ℝ)/2)*s^2)) by
    funext s; congr 1; ring, h]
  rw [show Real.pi / ((1 : ℝ)/2) = 2*Real.pi by ring]
  exact div_self (by positivity)

theorem cutoffCenteredSignPhi_integrable (n : ℕ) (m : Fin n → ℝ) :
    Integrable (cutoffCenteredSignPhi n m) := by
  let b := Real.pi * Real.sqrt n / 2


  have hFun : cutoffCenteredSignPhi n m = (Set.Icc (-b) b).indicator (centeredIndependentSignPhi n m) := by
    funext s
    change (if |s| ≤ b then _ else _) = _
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [hFun, integrable_indicator_iff measurableSet_Icc]
  exact (continuous_centeredIndependentSignPhi n m).continuousOn.integrableOn_compact isCompact_Icc

theorem cutoffCenteredSignPhi_integral (n : ℕ) (m : Fin n → ℝ) (x : ℝ) :
    (∫ s : ℝ, cutoffCenteredSignPhi n m s * Complex.exp (-(x*s : ℝ)*Complex.I)) =
      ∫ s : ℝ in -(Real.pi/signLatticeSpacing n)..Real.pi/signLatticeSpacing n,
        centeredIndependentSignPhi n m s * Complex.exp (-(x*s : ℝ)*Complex.I) := by
  let b := Real.pi * Real.sqrt n / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : Real.pi / signLatticeSpacing n = b := by unfold signLatticeSpacing b; rw [div_div_eq_mul_div]
  have hf (s : ℝ) : cutoffCenteredSignPhi n m s * Complex.exp (-(x*s : ℝ)*Complex.I) =
    Set.indicator (Set.Icc (-b) b) (fun s => centeredIndependentSignPhi n m s *
      Complex.exp (-(x*s : ℝ)*Complex.I)) s := by
    unfold cutoffCenteredSignPhi
    simp only [Set.indicator, Set.mem_Icc, ← abs_le]
    split <;> simp_all only [zero_mul, b]
  simp_rw [hf]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, hb']
  exact (intervalIntegral.integral_of_le (by linarith : -b ≤ b)).symm

noncomputable def signLocalError (n : ℕ) (m : Fin n → ℝ) : ℝ :=
  (∫ s : ℝ, ‖cutoffCenteredSignPhi n m s -(Real.exp (-s^2/2) : ℂ)‖) / (2*Real.pi)

theorem signLocalError_nonneg (n : ℕ) (m : Fin n → ℝ) : 0 ≤ signLocalError n m :=
  div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)

theorem independentSignLattice_uniform_error {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (k : ℤ) :
    |independentSignLatticeMass n m k / signLatticeSpacing n -
      standardNormalDensity (signLatticeOrigin n m + signLatticeSpacing n*(k : ℝ))| ≤
      signLocalError n m := by
  let x := signLatticeOrigin n m + signLatticeSpacing n*(k : ℝ)
  let G (s : ℝ) : ℂ := Real.exp (-s^2/2)
  have hG : Integrable G := by
    have hMeas : Continuous G := by unfold G; fun_prop
    have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)/2) (by norm_num)
    apply h.mono' hMeas.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      change ‖((Real.exp (-s^2/2) : ℝ) : ℂ)‖ ≤ Real.exp (-((1 : ℝ)/2)*s^2)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact le_of_eq (congrArg Real.exp (by ring))
  have H := inverseFourier_pointwise_le_integral_norm _ G
    (cutoffCenteredSignPhi_integrable n m) hG x
  unfold G at H
  rw [cutoffCenteredSignPhi_integral, independentSignLattice_inversion hn,
    standardNormalDensity_fourier_inverse, ← mul_sub, ← Complex.ofReal_sub,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs] at H
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
  rw [mul_comm _ (2*Real.pi)]
  exact H

theorem signLocalError_tendsto_zero {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) :
    Tendsto (fun j => signLocalError (n j) (m j)) atTop (𝓝 0) := by
  simpa only [signLocalError, zero_div] using
    (cutoffCenteredSignPhi_L1_tendsto_zero m u hn hu hM).div_const (2*Real.pi)

end Paper
