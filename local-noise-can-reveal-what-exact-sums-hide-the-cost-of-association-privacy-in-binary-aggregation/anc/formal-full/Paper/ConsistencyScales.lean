import Paper.ConsequenceScales
import Paper.ArbitraryTolerance

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

noncomputable def consistencyTolerance (n T : ℕ) : ℝ :=
  (n : ℝ)^(-Real.sqrt ((n : ℝ)/T))

theorem consistencyTolerance_mem (n T : ℕ) (hn : 1 ≤ n) :
    consistencyTolerance n T ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,?_⟩
  simpa only [consistencyTolerance,Real.rpow_zero] using
    Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr (Real.sqrt_nonneg ((n : ℝ)/T)))

theorem consistencyTolerance_superpolynomial {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hr : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (hT : ∀ᶠ j in atTop, 0 < T j) (A : ℝ) :
    ∀ᶠ j in atTop, consistencyTolerance (n j) (T j) ≤ (n j : ℝ)^(-A) := by
  have hg : ∀ᶠ j in atTop, (max 0 A)^2 * aspectRatio n T j < 1 := by
    have h := (hr.const_mul ((max 0 A)^2))
    simp only [mul_zero] at h
    exact h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hT, hg] with j hj hTj hjg
  have hN : (1 : ℝ) ≤ n j := by exact_mod_cast hj
  have hP : 0 < (T j : ℝ) := by exact_mod_cast hTj
  have hd : 0 < aspectRatio n T j := div_pos hP (zero_lt_one.trans_le hN)
  have ha₂ := (lt_div_iff₀ hd).2 (by simpa only [mul_comm] using hjg)
  have he : 1 / aspectRatio n T j = (n j : ℝ)/(T j : ℝ) := by rw [one_div, aspectRatio, inv_div]
  rw [he] at ha₂
  have hs : max 0 A ≤ Real.sqrt ((n j : ℝ)/T j) :=
    (sq_le_sq₀ (le_max_left _ _) (Real.sqrt_nonneg _)).1
      (by rw [Real.sq_sqrt (by positivity)]; exact ha₂.le)
  exact Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ((le_max_right _ _).trans hs))

theorem consistencyTolerance_rateTarget_tendsto_zero {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : ∀ᶠ j in atTop, 0 < T j)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) :
    Tendsto (fun j => rateTarget (n j) (T j) (consistencyTolerance (n j) (T j))) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hr
  have hlim : Tendsto (fun j => aspectRatio n T j + Real.sqrt (aspectRatio n T j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,add_zero] using hr.add hs
  have hE : ∀ᶠ j in atTop, let r := rateTarget (n j) (T j) (consistencyTolerance (n j) (T j))
      0 ≤ r ∧ r ≤ aspectRatio n T j + Real.sqrt (aspectRatio n T j) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 2),hT] with j hj hTj
    have hδ := consistencyTolerance_mem (n j) (T j) (by omega)
    have hJ := (momentOrder_bounds hj hTj hδ.1 hδ.2).1
    refine ⟨le_min (by norm_num) (by positivity),?_⟩
    have hM := momentOrder_polynomialTolerance (T := T j) hj (Real.sqrt ((n j : ℝ)/T j))
    have hN : 0 < (n j : ℝ) := by exact_mod_cast (show 0 < n j by omega)
    have ht : 0 < (T j : ℝ) := by exact_mod_cast hTj
    have hw : 0 < aspectRatio n T j := div_pos ht hN
    have hX : Real.sqrt ((n j : ℝ)/T j) = (Real.sqrt (aspectRatio n T j))⁻¹ := by
      rw [← Real.sqrt_inv, aspectRatio, inv_div]
    have hEq : (T j : ℝ)*(1+Real.sqrt ((n j : ℝ)/T j))/(n j : ℝ) =
        aspectRatio n T j + Real.sqrt (aspectRatio n T j) := by
      rw [hX]
      have hSq := Real.sq_sqrt hw.le
      have hnz := (Real.sqrt_pos.2 hw).ne'
      calc
        _ = aspectRatio n T j * (1 + (Real.sqrt (aspectRatio n T j))⁻¹) := by unfold aspectRatio; ring
        _ = _ := by field_simp; nlinarith only [hSq]
    unfold rateTarget
    rw [consistencyTolerance,hM]
    exact (min_le_right _ _).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le) hN.le).trans_eq hEq)
  exact squeeze_zero' (hE.mono (fun _ h => h.1)) (hE.mono (fun _ h => h.2)) hlim

theorem exactRateTarget_tendsto_zero_iff {n T : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => rateTarget (n j) (T j) 0) atTop (𝓝 0) ↔
      Asymptotics.IsLittleO atTop (fun j => (T j : ℝ)) (fun j => Real.sqrt (n j : ℝ)) := by
  let r (j : ℕ) := (T j : ℝ)/Real.sqrt (n j : ℝ)
  have hPos : ∀ᶠ j in atTop, 0 < (n j : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact_mod_cast hj
  have hEq : ∀ᶠ j in atTop, rateTarget (n j) (T j) 0 = min 1 ((r j)^2) := by
    filter_upwards [hPos] with j hj
    unfold rateTarget momentOrder
    simp only [ite_true]
    unfold r
    rw [div_pow, Real.sq_sqrt hj.le, pow_two]
  have hSmall : Asymptotics.IsLittleO atTop (fun j => (T j : ℝ)) (fun j => Real.sqrt (n j : ℝ)) ↔
      Tendsto r atTop (𝓝 0) := by
    apply Asymptotics.isLittleO_iff_tendsto'
    filter_upwards [hPos] with j hj
    exact fun h => False.elim ((Real.sqrt_pos.2 hj).ne' h)
  rw [hSmall]
  constructor
  · intro h
    have hz := h.congr' hEq
    have hP : Tendsto (fun j => r j ^ 2) atTop (𝓝 0) := by
      refine hz.congr' ?_
      filter_upwards [hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
      have hh : r j^2 ≤ 1 := by
        by_contra! h
        rw [min_eq_left h.le] at hj
        exact lt_irrefl _ hj
      exact min_eq_right hh
    have hS := (Real.continuous_sqrt.tendsto 0).comp hP
    change Tendsto (fun j => Real.sqrt (r j^2)) atTop (𝓝 (Real.sqrt 0)) at hS
    simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hS
    exact hS.congr (fun j => abs_of_nonneg (by unfold r; positivity))
  · intro h
    have hP := (tendsto_const_nhds (x := (1 : ℝ))).min (h.pow 2)
    have h' : Tendsto (fun j => min 1 (r j^2)) atTop (𝓝 0) := by norm_num at hP ⊢; exact hP
    exact h'.congr' (hEq.mono fun _ h => h.symm)

end Paper
