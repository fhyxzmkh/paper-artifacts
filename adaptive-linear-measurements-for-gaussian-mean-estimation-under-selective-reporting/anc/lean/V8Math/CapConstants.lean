import V8Math.CapProtocol
import Mathlib.Analysis.Real.Pi.Bounds

open Real
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace V8.RealModel
noncomputable section

/-- The two rows in the table in Section 3. -/
inductive CapRange : ℕ → ℝ → ℝ → ℝ → Prop
  | first : CapRange 18 0.010 100 0.014
  | second : CapRange 19 0.005 250 0.0008

def capPert (x : ℝ) := (0.060094 + 3.5*x^2)*x^2
def capExcess (p : ℕ) (x : ℝ) := (1+capPert x)^(p-1) - 1
def capScale (x : ℝ) := capBiasUnit^2 * x^4
def capSquare (x : ℝ) := capBiasUnit^2 * x^2
def capMeanCost (x : ℝ) := 1 - capSquare x - (128 + 6.1 * capBiasUnit^2) * x^4
def capCrossCost (x M : ℝ) := 16*1.13*x/(capBiasUnit*√M)

/-- In original MSE units, with N counting all reports. -/
def capU (N x : ℝ) :=
  capSquare x + (1-capSquare x)/(N-48) - capScale x * (8 * 0.13716510 - 19*x^2)

def capL (p : ℕ) (N x M : ℝ) :=
  capSquare x * (1-capExcess p x) + capMeanCost x/(N+100)
  - capScale x * (72*x^2 + capCrossCost x M) - 1/10^18

theorem biasUnit_bounds :
    0.63661977 ≤ capBiasUnit^2 ∧ capBiasUnit^2 ≤ 0.63662 ∧
    0.79788456 ≤ capBiasUnit ∧ capBiasUnit ≤ 1 := by
  have hπ : 0 < π := pi_pos
  have e : capBiasUnit^2 = 2/π := Real.sq_sqrt (by positivity)
  have hlo : 0.63661977 ≤ capBiasUnit^2 := by
    rw [e,le_div_iff₀ hπ]
    linarith only [Real.pi_lt_d20]
  have hhi : capBiasUnit^2 ≤ 0.63662 := by
    rw [e,div_le_iff₀ hπ]
    linarith only [Real.pi_gt_d20]
  have h : 0 ≤ capBiasUnit := Real.sqrt_nonneg _
  have sharp : (0.79788456:ℝ)^2 ≤ capBiasUnit^2 := by
    rw [e,le_div_iff₀ hπ]
    linarith only [Real.pi_lt_d20]
  exact ⟨hlo,hhi,(sq_le_sq₀ (by norm_num) h).mp sharp,by nlinarith⟩

theorem biasUnit_pos : 0 < capBiasUnit :=
  lt_of_lt_of_le (by norm_num) biasUnit_bounds.2.2.1

theorem capScale_pos {x : ℝ} (hx : 0 < x) : 0 < capScale x :=
  mul_pos (pow_pos biasUnit_pos _) (pow_pos hx _)

theorem capRange_conditions {p : ℕ} {E M g : ℝ} (h : CapRange p E M g) :
    0.001 ≤ E ∧ E ≤ 0.01 ∧ 100 ≤ M ∧ M ≤ 250 ∧ 18 ≤ p ∧ p ≤ 19 ∧ 0 < g := by
  cases h <;> norm_num

theorem cap_enough_reports {N E M g x : ℝ} {p : ℕ} (h : CapRange p E M g)
    (hn : 0 ≤ N) (hx : 0.001 ≤ x) (he : x ≤ E) (hs : M ≤ N*x^2) :
    1000000 ≤ N := by
  obtain ⟨_,hE,hM,_⟩ := capRange_conditions h
  have hq := mul_le_mul_of_nonneg_left
    (show x^2 ≤ 0.01^2 by nlinarith) hn
  linarith only [hM,hs,hq]

/-- Monotonic secant slope. No truncation of the binomial expansion. -/
theorem cap_pow_scale (k : ℕ) {x E : ℝ} (hx : 0 ≤ x) (he : x ≤ E) :
    ((1+capPert x)^k-1)*E^2 ≤ ((1+capPert E)^k-1)*x^2 := by
  have hq : x^2 ≤ E^2 := by nlinarith
  have ht : capPert x ≤ capPert E :=
    mul_le_mul (by linarith : 0.060094 + 3.5*x^2 ≤ 0.060094 + 3.5*E^2) hq
      (sq_nonneg _) (by positivity)
  have ht0 : 0 ≤ capPert x := by unfold capPert; positivity
  have ht1 : capPert x * E^2 ≤ capPert E * x^2 := by
    unfold capPert
    nlinarith only [mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ x^2*E^2 by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ 1+capPert x)
      (add_le_add_right ht 1) k) ht1 (mul_nonneg ht0 (sq_nonneg _))
        (pow_nonneg (by linarith) _)
    rw [pow_succ _ k, pow_succ (1+capPert E) k]
    linarith only [h1,ih]

theorem cap_excess_bound (p : ℕ) {x E : ℝ} (hx : 0 < x) (he : x ≤ E) :
    capExcess p x ≤ capExcess p E / E^2 * x^2 := by
  have ep := hx.trans_le he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < E^2)]
  exact cap_pow_scale (p-1) hx.le he

/-- A rational lower envelope for the final difference, including the
    pilot sample, the common-prior information cost and both finite tails. -/
def rationalMargin (p : ℕ) (E M root : ℝ) :=
  8*0.13716510 - capExcess p E/E^2 - 91*E^2 -
    16*1.13*E/(0.79788456*root) - 148/(0.63661977*(M-48*E^2)*M) -
    131.88339*E^2/(0.63661977*M) - 0.000001571

theorem cap_first_margin : 0.0145055 < rationalMargin 18 0.010 100 10 := by
  norm_num [rationalMargin,capExcess,capPert]

theorem cap_second_margin : 0.0008572 < rationalMargin 19 0.005 250 15.811388 := by
  norm_num [rationalMargin,capExcess,capPert]

theorem cap_margin_root {p : ℕ} {E M g : ℝ} (h : CapRange p E M g) :
    ∃ r, 0 < r ∧ r ≤ √M ∧ g < rationalMargin p E M r := by
  cases h with
  | first =>
    exact ⟨10,by norm_num,by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num,
      lt_trans (by norm_num) cap_first_margin⟩
  | second =>
    exact ⟨15.811388,by norm_num,by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num,
      lt_trans (by norm_num) cap_second_margin⟩

end
end V8.RealModel
