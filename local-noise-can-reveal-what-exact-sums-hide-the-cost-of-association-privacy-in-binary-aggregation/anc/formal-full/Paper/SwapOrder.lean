import Paper.SwapProjectionBound
import Paper.SwapOrderNumeric

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set

variable {A : Type*} [Fintype A]

noncomputable def swapInterpolationConstant (S : ℝ) : ℝ := 4*Real.exp 1*(1+S)/S

noncomputable def swapTaylorConstant (R : ℝ) : ℝ := 2*(1+2*R)

noncomputable def swapTestFrequency (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

theorem projectionCumulant_gap_at_sampleSize (p : Fin 4 → A → ℝ) (z : A → ℝ)
    (hprob : ∀ i, ∑ a, p i a = 1) (hp : ∀ i a, 0 ≤ p i a)
    {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {R S E : ℝ} (hR : 0 ≤ R) (hS : 0 < S) (hE : 0 ≤ E)
    (hslit : ∀ i, ∀ s ∈ Icc 0 (swapTestFrequency n*S),
      projectionCharacteristic (p i) z s ∈ Complex.slitPlane)
    (hhalf : ∀ i, ∀ s ∈ Icc 0 (swapTestFrequency n*S), 1/2 ≤ ‖projectionCharacteristic (p i) z s‖)
    (hmom : ∀ i, ∀ j : ℕ, 0 < j → j ≤ L+1 → ∑ u, p i u * |z u|^j ≤ R)
    (hgap : ∀ s ∈ Icc 0 S, ‖((n : ℂ)/2) * twoPairGap
      (fun i => Complex.log (projectionCharacteristic (p i) z (swapTestFrequency n*s)))‖ ≤ E)
    {k : ℕ} (hk : k ≤ L) :
    |twoPairRealGap (fun i => projectionCumulant (p i) z k)| ≤
      (k.factorial : ℝ)*swapInterpolationConstant S^L *
        (2*E*(n : ℝ)^((k : ℝ)/2-1) +
          4*(swapTaylorConstant R*S)^(L+1)*(n : ℝ)^(((k : ℝ)-(L : ℝ)-1)/2)) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfreq : 0 < swapTestFrequency n := by unfold swapTestFrequency; positivity
  have h' : ∀ s ∈ Icc 0 S, ‖(((n : ℝ)/2 : ℝ) : ℂ) * twoPairGap
      (fun i => Complex.log (projectionCharacteristic (p i) z (swapTestFrequency n*s)))‖ ≤ E := by
    intro s hs
    push_cast
    exact hgap s hs
  exact projection_cumulant_unscale hn₀
    (projectionCumulant_gap_bound p z hprob hp hR hS hfreq (by positivity) hE hL
      hslit hhalf hmom h' hk)

/-- The sample-size-independent constant for the swap estimate at growing order. -/
noncomputable def swapGrowingConstant (R S E₁ : ℝ) : ℝ :=
  max (2*E₁) 4 * swapInterpolationConstant S^64 * max 1 (swapTaylorConstant R*S)^65

theorem projectionCumulant_gap_growing (p : Fin 4 → A → ℝ) (z : A → ℝ)
    (hprob : ∀ i, ∑ a, p i a = 1) (hp : ∀ i a, 0 ≤ p i a)
    {n h : ℕ} (hn : 0 < n) (hh : 1 ≤ h)
    {R S E₁ D : ℝ} (hR : 0 ≤ R) (hS : 0 < S) (hE₁ : 0 ≤ E₁) (hD : 0 ≤ D)
    (hslit : ∀ i, ∀ s ∈ Icc 0 (swapTestFrequency n*S),
      projectionCharacteristic (p i) z s ∈ Complex.slitPlane)
    (hhalf : ∀ i, ∀ s ∈ Icc 0 (swapTestFrequency n*S), 1/2 ≤ ‖projectionCharacteristic (p i) z s‖)
    (hmom : ∀ i, ∀ j : ℕ, 0 < j → j ≤ 64*h+1 → ∑ u, p i u * |z u|^j ≤ R)
    (hgap : ∀ s ∈ Icc 0 S, ‖((n : ℂ)/2) * twoPairGap
      (fun i => Complex.log (projectionCharacteristic (p i) z (swapTestFrequency n*s)))‖ ≤ E₁*D)
    {k : ℕ} (hk : k ≤ h) :
    |twoPairRealGap (fun i => projectionCumulant (p i) z k)| ≤
      swapGrowingConstant R S E₁^h * (h : ℝ)^h *
        ((n : ℝ)^((h : ℝ)/2-1)*D + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hL : 0 < 64*h := by omega
  have hk' : k ≤ 64*h := by omega
  let K := swapInterpolationConstant S
  let B := max 1 (swapTaylorConstant R*S)
  have hK : 1 ≤ K := by
    unfold K swapInterpolationConstant
    apply (le_div_iff₀ hS).2
    have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hS.le)]
  have hB : 1 ≤ B := le_max_left _ _
  apply swap_growing_order_arithmetic hn₁ hD hK hB hh hk
  refine (projectionCumulant_gap_at_sampleSize p z hprob hp hn hL hR hS (mul_nonneg hE₁ hD)
    hslit hhalf hmom hgap hk').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show 2*(E₁*D) = 2*E₁*D by ring]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn₀.le _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by unfold swapTaylorConstant; positivity) (le_max_right _ _) _

end Paper

