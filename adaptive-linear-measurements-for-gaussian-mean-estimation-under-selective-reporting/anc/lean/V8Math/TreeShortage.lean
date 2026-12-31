import V8Math.TreeTailScale
import Mathlib.Analysis.Complex.ExponentialBounds

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace V8.RealModel
noncomputable section
namespace Search

private theorem exp_two_half : (10:ℝ) ≤ exp (5/2) := by
  have h₁ : (8:ℝ)/3 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h₂ : (3:ℝ)/2 ≤ exp (1/2) := by linarith [add_one_le_exp ((1:ℝ)/2)]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) h₁ 2) h₂
    (by norm_num) (by positivity : 0 ≤ (exp (1:ℝ))^2)
  rw [← exp_natCast_mul,← exp_add] at h
  norm_num at h ⊢
  linarith only [h]

theorem normal_base_tail_lower {t : ℝ} (ht : 128 ≤ t) :
    8*phi t/t ≤ Q (treeBaseTail t+1) := by
  let u := t-3/t
  have ht0 : 0 < t := by linarith
  have hthird : 3/t ≤ 1 := (div_le_one ht0).mpr (by linarith)
  have hu : 2 ≤ u := by dsimp [u]; linarith
  have hut : u ≤ t := sub_le_self _ (by positivity)
  have huv : 4/(5*t) ≤ u/(u^2+1) := by
    have h₁ : (4:ℝ) ≤ u^2 := (by norm_num : (2:ℝ)^2 = 4) ▸ pow_le_pow_left₀ (by norm_num) hu 2
    have h₂ := mul_le_mul_of_nonneg_left hut (show 0 ≤ u by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h₁,h₂]
  have he : (5:ℝ)/2 ≤ (t^2-u^2)/2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 3/t by positivity) hthird 2
    have hId : t^2-u^2 = 6-(3/t)^2 := by dsimp [u]; field_simp; ring
    linarith only [hsq,hId]
  have hp : 10*phi t ≤ phi u := by
    calc
      _ ≤ phi t*exp ((t^2-u^2)/2) := by
        rw [mul_comm (10:ℝ) (phi t)]
        exact mul_le_mul_of_nonneg_left (exp_two_half.trans (exp_le_exp.mpr he)) (phi_pos _).le
      _ = _ := by
        rw [phi_eq,phi_eq,mul_assoc,← exp_add]
        congr 2
        ring
  change 8*phi t/t ≤ Q (treeBaseTail t+1)
  rw [show treeBaseTail t+1=u by unfold treeBaseTail u; ring]
  calc
    _ = (10*phi t)*(4/(5*t)) := by ring
    _ ≤ phi u*(u/(u^2+1)) := mul_le_mul hp huv (by positivity) (phi_pos _).le
    _ ≤ _ := mills_lower _

theorem baseline_hit_expectation {n : ℕ} {ε μ t : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone n ε t) (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P) :
    2*(ranks t ε:ℝ) ≤ (n:ℝ)*P.real (Ioi (treeBaseTail t)) ∧
      2*(ranks t ε:ℝ) ≤ (n:ℝ)*P.real (Iio (-treeBaseTail t)) := by
  have hε : ε ∈ Icc (0:ℝ) (1/2) := ⟨z.sel.1.le,z.sel.2⟩
  have hτ := z.tau_high
  have ht0 := z.tp
  have hT := normal_base_tail_lower z.big
  have hLow : 4*phi t/t ≤ (1-ε)*Q (treeBaseTail t+1) := by
    calc
      _ = (1/2)*(8*phi t/t) := by ring
      _ ≤ (1-ε)*Q (treeBaseTail t+1) :=
        mul_le_mul (by linarith only [hε.2]) hT (by positivity [phi_pos t]) (by linarith only [hε.2])
  have h (p : ℝ) (hp : (1-ε)*Q (treeBaseTail t+1) ≤ p) :
      2*(ranks t ε:ℝ) ≤ (n:ℝ)*p := by
    have hh : 2*cutoff t ε n ≤ p := by
      calc
        _ ≤ 2*(2*phi t/t) := mul_le_mul_of_nonneg_left hτ (by norm_num)
        _ = 4*phi t/t := by ring
        _ ≤ _ := hLow.trans hp
    have hn := z.np
    have hm := mul_le_mul_of_nonneg_right hh hn.le
    rw [cutoff] at hm
    have hEq : 2*((ranks t ε:ℝ)/n)*n = 2*(ranks t ε:ℝ) := by field_simp
    rwa [hEq,mul_comm p (n:ℝ)] at hm
  exact ⟨h _ (right_hit_probability hμ hε hp).1,h _ (left_hit_probability hμ hε hp).1⟩

theorem hit_shortage_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {Y : Fin n → Ω → ℝ} (mY : ∀ i, Measurable (Y i))
    (hInd : iIndepFun Y P) (l : ℝ) (hmean : 2*(k:ℝ) ≤ rate P Y l) :
    P.real {ω | hits Y l ω < k} ≤ exp (-(k:ℝ)/10) := by
  let a := (1/2:ℝ)^k
  let g := fun ω => (1/2:ℝ)^hits Y l ω
  have ha : 0 < a := by positivity
  have hA : {ω | hits Y l ω < k} ⊆ {ω | a ≤ g ω} := by
    intro ω hω
    change hits Y l ω < k at hω
    change (1/2:ℝ)^k ≤ (1/2:ℝ)^hits Y l ω
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω.le
  have hi : Integrable g P := test_integrable P mY l _
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun ω => by
    change 0 ≤ g ω
    dsimp [g]
    positivity)) hi a
  have hBound : P.real {ω | a ≤ g ω} ≤ exp (rate P Y l*((1/2:ℝ)-1))/a := by
    rw [le_div_iff₀ ha,mul_comm]
    exact hMark.trans (pgf mY hInd l (1/2) (by norm_num))
  apply (measureReal_mono hA).trans (hBound.trans _)
  have heq : exp (rate P Y l*((1/2:ℝ)-1))/a =
      exp (rate P Y l*((1/2:ℝ)-1)+(k:ℝ)*log 2) := by
    dsimp [a]
    rw [exp_add,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2),one_div,inv_pow,div_inv_eq_mul]
  rw [heq]
  apply exp_le_exp.mpr
  have hlog : log (2:ℝ) ≤ 9/10 := by linarith [log_two_lt_d9]
  nlinarith only [hmean,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

end Search
end
end V8.RealModel

