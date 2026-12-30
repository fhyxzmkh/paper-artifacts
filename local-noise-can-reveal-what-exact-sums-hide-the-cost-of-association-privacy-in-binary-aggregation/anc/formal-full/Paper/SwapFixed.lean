import Paper.SwapApplied
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

open Filter Asymptotics

namespace Paper

/-- For fixed k, every lower-order normalized cumulant swap discrepancy vanishes
uniformly in the direction, the exchanged set, and the two rows. -/
theorem normalized_rowCumulant_swap_fixed_uniform {ε : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hj : j ≤ k) {n T : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Q : ∀ l, Channel (T l)) (hQ : ∀ l, PureLDP (Q l) ε)
    (hd : IsLittleO atTop (fun l => D (Q l) (n l)) (fun l => (n l : ℝ)^(1-(k : ℝ)/2))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, ∀ (v : Fin (T l) → ℝ)
      (I : Finset (Fin (T l))) (a b : Row (T l)),
      |twoPairRealGap (fun i => projectionCumulant (fourSwappedMass (Q l) I a b i)
        (rowProjection (normalizedDirection (Q l) v (k+1))) j)| ≤ η := by
  let N (l : ℕ) : ℝ := n l
  let d (l : ℕ) : ℝ := D (Q l) (n l)
  let S := swapSampleInterval ε
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hnl : ∀ᶠ l in atTop, 2 ≤ n l := hn.eventually (eventually_ge_atTop 2)
  have hN₀ : ∀ᶠ l in atTop, 0 < N l := by
    filter_upwards [hnl] with l hl
    change 0 < (n l : ℝ)
    exact_mod_cast (show 0 < n l by omega)
  have hD₀ (l : ℕ) : 0 ≤ d l := (D_mem_unitInterval (Q l) (n l)).1
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hscaled : Tendsto (fun l => d l * (N l)^((k : ℝ)/2-1)) atTop (nhds 0) := by
    have he : ∀ᶠ l in atTop, (N l)^(1-(k : ℝ)/2) = 0 → d l = 0 := by
      filter_upwards [hN₀] with l hl
      exact fun hz => False.elim ((Real.rpow_pos_of_pos hl _).ne' hz)
    have H := (isLittleO_iff_tendsto' he).mp hd
    refine H.congr' ?_
    filter_upwards [hN₀] with l hl
    rw [div_eq_mul_inv, ← Real.rpow_neg hl.le, show -(1-(k : ℝ)/2) = (k : ℝ)/2-1 by ring]
  have hrem : Tendsto (fun l => (N l)^(((j : ℝ)-(k : ℝ)-1)/2)) atTop (nhds 0) := by
    have hr : 0 < ((k : ℝ)-(j : ℝ)+1)/2 := by linarith
    have H := (tendsto_rpow_neg_atTop hr).comp hN
    change Tendsto (fun l => (N l)^(-(((k : ℝ)-(j : ℝ)+1)/2))) atTop (nhds 0) at H
    simpa only [ show -(((k : ℝ)-(j : ℝ)+1)/2) =
      ((j : ℝ)-(k : ℝ)-1)/2 by ring] using H
  let A := (j.factorial : ℝ) * swapInterpolationConstant S^k
  let B := 4 * (swapTaylorConstant (Real.exp ε) * S)^(k+1)
  have htotal : Tendsto (fun l => A * (24 * (d l * (N l)^((k : ℝ)/2-1)) +
      B * (N l)^(((j : ℝ)-(k : ℝ)-1)/2))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((hscaled.const_mul (24 : ℝ)).add (hrem.const_mul B)).const_mul A
  have hA : 0 ≤ A := by
    unfold A swapInterpolationConstant S
    have := swapSampleInterval_pos ε
    positivity
  intro η hη
  have hsmall := htotal.eventually (gt_mem_nhds hη)
  have hsmallD := hscaled.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))
  filter_upwards [hnl, hsmall, hsmallD] with l hln hbound hDsmall
  intro v I a b
  have hNl : (1 : ℝ) ≤ N l := by
    change (1 : ℝ) ≤ (n l : ℝ)
    exact_mod_cast (show 1 ≤ n l by omega)
  have hDle : d l ≤ 1/8 := by
    have hR : 1 ≤ (N l)^((k : ℝ)/2-1) := by
      have he : (0 : ℝ) ≤ (k : ℝ)/2-1 := by linarith
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hNl he
    exact (le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (hD₀ l))
      hDsmall.le)
  have hm : d l * (N l)^((j : ℝ)/2-1) ≤ d l * (N l)^((k : ℝ)/2-1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNl (by linarith)) (hD₀ l)
  refine (normalized_rowCumulant_swap_bound (Q l) v (hQ l) I a b hln (by omega) hj hDle).trans ?_
  refine le_trans ?_ hbound.le
  change A * (24 * d l * (N l)^((j : ℝ)/2-1) +
     B * (N l)^(((j : ℝ)-(k : ℝ)-1)/2)) ≤ _
  rw [mul_assoc (24 : ℝ) (d l)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 24)) le_rfl) hA

end Paper
