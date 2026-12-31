import V8Math.SignalBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem standardG_tail_symmetry (x : ℝ) : Q (-x) = 1 - Q x := by
  have he : Iio x =ᵐ[standardG] Iic x := by
    filter_upwards [normal_avoid x] with z hz
    change z < x ↔ z ≤ x
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hz⟩
  have hc := measureReal_compl (μ := standardG) (s := Ioi x) measurableSet_Ioi
  rw [Set.compl_Ioi,probReal_univ,real_tail,sub_zero] at hc
  rw [← standardG_lt,measureReal_congr he,hc]

theorem oddGaussianTail_limit : Tendsto oddGaussianTail atTop (𝓝 1) := by
  have he : oddGaussianTail = fun x => 1-Q x-Q x := by
    funext x
    rw [oddGaussianTail,standardG_tail_symmetry]
  rw [he]
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub Q_limit).sub Q_limit

theorem oddGaussianTail_limit_neg : Tendsto oddGaussianTail atBot (𝓝 (-1)) := by
  have h := (oddGaussianTail_limit.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def,oddGaussianTail_odd,neg_neg] using h

theorem oddGaussianTail_bound (x : ℝ) : |oddGaussianTail x| ≤ 1 := by
  rw [oddGaussianTail,standardG_tail_symmetry]
  exact abs_le.mpr ⟨by linarith [Q_pos x,Q_pos (-x),standardG_tail_symmetry x],
    by linarith [Q_pos x]⟩

theorem dOddGaussianTail (x : ℝ) : HasDerivAt oddGaussianTail (2*phi x) x := by
  have he : capBiasUnit * Real.exp (-x^2/2) = 2*phi x := by
    rw [← capBiasUnit_density,phi_eq,phi_eq]
    norm_num
    ring
  exact he ▸ oddGaussianTail_deriv x

theorem oddGaussianTail_moment (n : ℕ) :
    (∫ x, oddGaussianTail x ^ n ∂standardG) =
      (1 - (-1:ℝ)^(n+1)) / (2*((n:ℝ)+1)) := by
  let f := fun x => oddGaussianTail x ^ (n+1)
  let g := fun x => phi x * oddGaussianTail x ^ n
  let a : ℝ := 2*(n+1:ℝ)
  have hd (x : ℝ) : HasDerivAt f (a*g x) x := by
    have h := (dOddGaussianTail x).pow (n+1)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
    unfold f a g
    convert h using 1
    ring
  have hg : Integrable g := by
    apply int_phi.mul_bdd (oddGaussianTail_meas.pow_const n).aestronglyMeasurable (c := 1)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (oddGaussianTail_bound x)
  have h := integral_of_hasDerivAt_of_tendsto (f' := fun y => a*g y) hd (hg.const_mul a)
    (oddGaussianTail_limit_neg.pow (n+1)) (oddGaussianTail_limit.pow (n+1))
  rw [integral_const_mul,one_pow] at h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ x, g x) = _ / a
  rw [eq_div_iff (show a ≠ 0 by unfold a; positivity),mul_comm]
  exact h

end
end V8.RealModel
