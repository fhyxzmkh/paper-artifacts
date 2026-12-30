import Paper.ConsequenceScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Paper.ArbitraryTolerance
import Paper.ExactSaturation

set_option autoImplicit false

open Filter
open scoped Topology

namespace Paper

noncomputable def exampleDimension (n : ℕ) : ℕ := ⌊(n : ℝ)^((3 : ℝ)/4)⌋₊

noncomputable def exampleTolerance (n : ℕ) : ℝ := Real.exp (-(Real.log (n : ℝ))^2)

theorem exampleTolerance_mem (n : ℕ) : exampleTolerance n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold exampleTolerance
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

theorem exampleDimension_bounds {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ)^((3 : ℝ)/4)/2 ≤ exampleDimension n ∧
      (exampleDimension n : ℝ) ≤ (n : ℝ)^((3 : ℝ)/4) := by
  let x := (n : ℝ)^((3 : ℝ)/4)
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 ≤ x := by
    have h : (2 : ℝ)^4 ≤ (n : ℝ)^3 := by
      exact (by norm_num : (2 : ℝ)^4 ≤ 3^3).trans (pow_le_pow_left₀ (by norm_num) hN 3)
    have hr : (0 : ℝ) ≤ 1/4 := by norm_num
    have h := Real.rpow_le_rpow (by positivity) h hr
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (Nat.cast_nonneg n)] at h
    norm_num at h
    exact h
  have hl := Nat.lt_floor_add_one x
  change x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

theorem exampleMomentOrder {n T : ℕ} (hn : 2 ≤ n) :
    momentOrder n T (exampleTolerance n) = min (T : ℝ) (1+Real.log n) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hl := Real.log_pos hn₁
  have hδ : 0 < exampleTolerance n := Real.exp_pos _
  unfold momentOrder
  rw [ite_eq_right hδ.ne', Real.log_div hn₀.ne' hδ.ne', exampleTolerance, Real.log_exp]
  congr 1
  field_simp
  ring

theorem exampleDimension_tendsto : Tendsto exampleDimension atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 (fun N => ?_)
  filter_upwards [eventually_ge_atTop 3, h.eventually (eventually_ge_atTop (2*(N : ℝ)))] with n hn hh
  have hl := (exampleDimension_bounds hn).1
  change 2*(N : ℝ) ≤ (n : ℝ)^((3 : ℝ)/4) at hh
  exact_mod_cast (show (N : ℝ) ≤ exampleDimension n by linarith)

theorem exampleRateTarget_tendsto_zero :
    Tendsto (fun n => rateTarget n (exampleDimension n) (exampleTolerance n)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℝ => Real.log x / x^((1 : ℝ)/4)) atTop (𝓝 0) := by
    have he : ∀ᶠ x : ℝ in atTop, x^((1 : ℝ)/4) = 0 → Real.log x = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact fun hz => False.elim ((Real.rpow_pos_of_pos hx _).ne' hz)
    exact (Asymptotics.isLittleO_iff_tendsto' he).mp (isLittleO_log_rpow_atTop (by norm_num))
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hNat
  have hUp : Tendsto (fun n : ℕ => (1 + Real.log n) / (n : ℝ)^((1 : ℝ)/4)) atTop (𝓝 0) := by
    have h := (hp.const_div_atTop 1).add (hl.comp hNat)
    change Tendsto (fun n : ℕ => 1 / (n : ℝ)^((1 : ℝ)/4) +
        Real.log n / (n : ℝ)^((1 : ℝ)/4)) atTop (𝓝 (0+0)) at h
    simpa only [← add_div,zero_add] using h
  refine squeeze_zero' ?_ ?_ hUp
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hT : 0 < exampleDimension n := by
      have h := (exampleDimension_bounds hn).1
      have he : 0 < ((n : ℝ)^((3 : ℝ)/4))/2 := div_pos
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _) (by norm_num)
      exact_mod_cast (he.trans_le h)
    have hJ := (momentOrder_bounds (by omega : 2 ≤ n) hT
      (exampleTolerance_mem n).1 (exampleTolerance_mem n).2).1
    exact le_min (by norm_num) (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hl₀ : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    unfold rateTarget
    rw [exampleMomentOrder (by omega : 2 ≤ n)]
    refine (min_le_right _ _).trans (le_trans (b := (exampleDimension n : ℝ)*(1+Real.log n)/n) ?_ ?_)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (Nat.cast_nonneg _)) hn₀.le
    · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (exampleDimension_bounds hn).2 (by linarith : 0 ≤ 1+Real.log (n : ℝ))) hn₀.le).trans_eq ?_
      have he : (n : ℝ)^((3 : ℝ)/4) * (n : ℝ)^((1 : ℝ)/4) = n := by
        rw [← Real.rpow_add hn₀, show (3 : ℝ)/4+1/4 = 1 by norm_num, Real.rpow_one]
      apply (div_eq_div_iff hn₀.ne' (Real.rpow_pos_of_pos hn₀ _).ne').mpr
      linear_combination (1+Real.log (n : ℝ))*he

theorem exampleExactInverseRatio_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ)/(exampleDimension n : ℝ)^2) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hNat
  have hUp : Tendsto (fun n : ℕ => 4/(n : ℝ)^((1 : ℝ)/2)) atTop (𝓝 0) := hp.const_div_atTop 4
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hUp
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < (n : ℝ)^((3 : ℝ)/4)/2 := div_pos (Real.rpow_pos_of_pos hn₀ _) (by norm_num)
  have hD := pow_le_pow_left₀ hq.le (exampleDimension_bounds hn).1 2
  apply (div_le_div_of_nonneg_left hn₀.le (pow_pos hq _) hD).trans_eq
  rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
  norm_num
  have hh : (n : ℝ)^((3 : ℝ)/2) = (n : ℝ)^((1 : ℝ)/2)*n := by
    rw [show (3 : ℝ)/2 = 1/2+1 by ring, Real.rpow_add hn₀, Real.rpow_one]
  rw [hh]
  field_simp

theorem examplePositiveTolerance_risks_tendsto_zero {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) :
    Tendsto (fun n => optimalCoordinateRisk n (exampleDimension n) ε (exampleTolerance n)) atTop (𝓝 0) ∧
    Tendsto (fun n => optimalRegularJointRisk n (exampleDimension n) ε (exampleTolerance n) γ B)
      atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,N,hN,h⟩ := arbitraryTolerance_rate ε γ B hε hγ hγ₁ hB
  have hT := exampleDimension_tendsto.eventually (eventually_ge_atTop N)
  have hC : Tendsto (fun n => C * rateTarget n (exampleDimension n) (exampleTolerance n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using exampleRateTarget_tendsto_zero.const_mul C
  have hBnd : ∀ᶠ n in atTop, 0 ≤ optimalCoordinateRisk n (exampleDimension n) ε (exampleTolerance n) ∧
      optimalCoordinateRisk n (exampleDimension n) ε (exampleTolerance n) ≤
        C * rateTarget n (exampleDimension n) (exampleTolerance n) ∧
      0 ≤ optimalRegularJointRisk n (exampleDimension n) ε (exampleTolerance n) γ B ∧
      optimalRegularJointRisk n (exampleDimension n) ε (exampleTolerance n) γ B ≤
        C * rateTarget n (exampleDimension n) (exampleTolerance n) := by
    filter_upwards [eventually_ge_atTop N,hT] with n hn ht
    have ht₀ : 0 < exampleDimension n := by omega
    have hj := (momentOrder_bounds (hN.trans hn) ht₀ (exampleTolerance_mem n).1 (exampleTolerance_mem n).2).1
    have hr : 0 ≤ rateTarget n (exampleDimension n) (exampleTolerance n) :=
      le_min (by norm_num) (by positivity)
    obtain ⟨hjl,hju,hcl,hcu,_⟩ := h n (exampleDimension n) hn ht (exampleTolerance n)
      (exampleTolerance_mem n).1 (exampleTolerance_mem n).2
    exact ⟨(mul_nonneg hc.le hr).trans hcl,hcu,(mul_nonneg hc.le hr).trans hjl,hju⟩
  exact ⟨squeeze_zero' (hBnd.mono fun _ h => h.1) (hBnd.mono fun _ h => h.2.1) hC,
    squeeze_zero' (hBnd.mono fun _ h => h.2.2.1) (hBnd.mono fun _ h => h.2.2.2) hC⟩

theorem exampleExactTolerance_risks_tendsto_quarter {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    Tendsto (fun n => optimalCoordinateRisk n (exampleDimension n) ε 0) atTop (𝓝 (1/4 : ℝ)) ∧
    Tendsto (fun n => optimalRegularJointRisk n (exampleDimension n) ε 0 γ B) atTop (𝓝 (1/4 : ℝ)) :=
  exactTolerance_risks_tendsto_quarter hε hγ hB tendsto_id exampleDimension_tendsto
    exampleExactInverseRatio_tendsto_zero

end Paper
