import Paper.ExactRate
import Paper.RateTestingSplit

set_option autoImplicit false

open Filter
open scoped Topology

namespace Paper

open ScalarRisk

theorem scalarRisk_low_information_lower (n : ℕ) {g : ℝ} (hn : 0 < n)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (1 - Real.sqrt ((n : ℝ)*g^2))/4 ≤ Rn n g := by
  let z : Fin (n+1) := 0
  let o : Fin (n+1) := Fin.last n
  have hz : representative z = fun _ => false := by
    funext i
    simp [representative,z]
  have ho : representative o = fun _ => true := by
    funext i
    simp [representative,o,i.isLt]
  have hneg : countMass g (fun _ : Fin n => false) = countMass (-g) (fun _ => true) := by
    funext k
    unfold countMass
    have h (y : Bits n) : bitWeight g (fun _ => false) y = bitWeight (-g) (fun _ => true) y := by
      unfold bitWeight
      exact Finset.prod_congr rfl (fun i _ => by cases y i <;> simp [transition, sub_eq_add_neg])
    simp only [h]
  have hT : TV (scalarMass n g o) (scalarMass n g z) ≤ Real.sqrt ((n : ℝ)*g^2) := by
    simp only [scalarMass, hz, ho, hneg]
    exact TV_sign_count_opposite_le n ⟨by linarith [hg.1],hg.2⟩
  have hzn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hZ : scalarTarget n z = 0 := by simp [z,scalarTarget]
  have hO : scalarTarget n o = 1 := by simp [o,scalarTarget,hzn]
  apply le_ciInf
  intro d
  have h := twoPoint_squaredRisk_lower (scalarMass n g o) (scalarMass n g z) d 1 0
    (countMass_nonneg hg _) (countMass_nonneg hg _) (by simp [scalarMass]) (by simp [scalarMass])
  change _ ≤ worstError (scalarMass n g) (scalarTarget n) d
  have hO' := squaredError_le_worstError (scalarMass n g) (scalarTarget n) d o
  have hZ' := squaredError_le_worstError (scalarMass n g) (scalarTarget n) d z
  unfold squaredError at hO' hZ'
  rw [hO] at hO'
  rw [hZ] at hZ'
  linarith only [h,hT,hO',hZ']


theorem equalGain_scalarRisk_tendsto_quarter {n T : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (fun j => (n j : ℝ)/(T j : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun j => Rn (n j) (equalGain ε (T j))) atTop (𝓝 (1/4 : ℝ)) := by
  have hN := hn.eventually (eventually_gt_atTop (0 : ℕ))
  have hP := hT.eventually (eventually_gt_atTop (0 : ℕ))
  have hg (j : ℕ) (hj : 0 < T j) : equalGain ε (T j) ∈ Set.Icc (0 : ℝ) 1 := by
    exact ScalarRisk.calibrated_gain_mem_Icc (equalGainMask_calibrated hε hj) ⟨0,hj⟩
  have hB : Tendsto (fun j => (n j : ℝ)*(equalGain ε (T j))^2) atTop (𝓝 0) := by
    have hl := hRatio.const_mul (ε^2/4)
    rw [mul_zero] at hl
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hl
    filter_upwards [hP] with j hj
    have h := pow_le_pow_left₀ (hg j hj).1 (equalGain_le_div hε hj) 2
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have hS : Tendsto (fun j => Real.sqrt ((n j : ℝ)*(equalGain ε (T j))^2)) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto _).comp hB
    change Tendsto (fun j => Real.sqrt ((n j : ℝ)*(equalGain ε (T j))^2)) atTop
      (𝓝 (Real.sqrt 0)) at hs
    simpa only [Real.sqrt_zero] using hs
  have hl : Tendsto (fun j => (1 - Real.sqrt ((n j : ℝ)*(equalGain ε (T j))^2))/4)
      atTop (𝓝 (1/4 : ℝ)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hS).div_const 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hN,hP] with j hnj htj
    exact scalarRisk_low_information_lower (n j) hnj (hg j htj)
  · filter_upwards [hP] with j htj
    exact Rn_le_quarter _ (hg j htj)

theorem exactTolerance_risks_tendsto_quarter {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (fun j => (n j : ℝ)/(T j : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun j => optimalCoordinateRisk (n j) (T j) ε 0) atTop (𝓝 (1/4 : ℝ)) ∧
    Tendsto (fun j => optimalRegularJointRisk (n j) (T j) ε 0 γ B) atTop (𝓝 (1/4 : ℝ)) := by
  have hN := hn.eventually (eventually_ge_atTop 2)
  have hP := hT.eventually (eventually_gt_atTop (0 : ℕ))
  have h := equalGain_scalarRisk_tendsto_quarter hε hn hT hRatio
  constructor
  · refine h.congr' ?_
    filter_upwards [hN,hP] with j hn' hT'
    exact (optimalCoordinateRisk_zero_eq hε hT' hn').symm
  · refine h.congr' ?_
    filter_upwards [hN,hP] with j hn' hT'
    exact (optimalRegularJointRisk_zero_eq hε hT' hn' hγ hB).symm

end Paper
