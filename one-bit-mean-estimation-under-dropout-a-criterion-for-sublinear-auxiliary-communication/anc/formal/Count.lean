import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

open MeasureTheory

/-- Bernstein expectation for a table h on counts. -/
def bern (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, h => h 0
  | n+1, h => p*bern p n (fun i => h (i+1)) + (1-p)*bern p n h

def deltaH (p : ℝ) (n : ℕ) (h : ℕ → ℝ) :=
  bern p (n-1) (fun i => h (i+1)) - bern p (n-1) h

/-- Directions can repeat. Every comparison is a distinct independent trial. -/
def tilted (p t : ℝ) : List ℝ → (ℕ → ℝ) → ℝ
  | [], h => h 0
  | z::zs, h => (p-t*z)*tilted p t zs (fun i => h (i+1)) + (1-(p-t*z))*tilted p t zs h

theorem at_zero (p : ℝ) (zs : List ℝ) (h : ℕ → ℝ) :
    tilted p 0 zs h = bern p zs.length h := by
  induction zs generalizing h with
  | nil => rfl
  | cons z zs ih => simp [tilted, ih, bern]

theorem tilt_derivative (p : ℝ) (zs : List ℝ) (h : ℕ → ℝ) :
    HasDerivAt (fun t => tilted p t zs h) (-zs.sum * deltaH p zs.length h) 0 := by
  induction zs generalizing h with
  | nil => simpa [tilted] using (hasDerivAt_const (0:ℝ) (h 0))
  | cons z zs ih =>
    have hp := ((hasDerivAt_id' (0:ℝ)).mul_const z).const_sub p
    have hx := (hp.mul (ih (fun i => h (i+1)))).add ((hp.const_sub 1).mul (ih h))
    simp only [List.sum_cons,List.length_cons,tilted]
    convert hx using 1
    simp only [at_zero, deltaH, Nat.add_sub_cancel, zero_mul,sub_zero]
    cases zs with
    | nil => simp; ring
    | cons b bs =>
      simp only [List.length_cons,Nat.add_sub_cancel,bern]
      ring

theorem bern_derivative (p : ℝ) (n : ℕ) (h : ℕ → ℝ) :
    HasDerivAt (fun t => bern t n h) ((n:ℝ)*deltaH p n h) p := by
  induction n generalizing h with
  | zero => simpa [bern] using (hasDerivAt_const p (h 0))
  | succ n ih =>
    have hp := hasDerivAt_id' p
    have hx := (hp.mul (ih (fun i => h (i+1)))).add ((hp.const_sub 1).mul (ih h))
    simp only [bern]
    convert hx using 1
    simp only [deltaH, Nat.add_sub_cancel,Nat.cast_add_one]
    cases n with
    | zero => simp; ring
    | succ n =>
      simp only [Nat.add_sub_cancel,bern]
      ring

theorem bern_continuous (n : ℕ) (h : ℕ → ℝ) : Continuous (fun p => bern p n h) :=
  continuous_iff_continuousAt.mpr fun p => (bern_derivative p n h).continuousAt

/-- The actual local count identity (12), including the empty window. -/
theorem count_identity (zs : List ℝ) (h : ℕ → ℝ) (δ z : ℝ)
    (hd : δ < 1/2) (hz : zs.sum = z*zs.length) :
    (∫ p in δ..(1-δ), (p-1/2)*deriv (fun t => tilted p t zs h) 0) / (1-2*δ) =
    z*((∫ p in δ..(1-δ), bern p zs.length h)/(1-2*δ) -
       (bern δ zs.length h + bern (1-δ) zs.length h)/2) := by
  let n := zs.length
  let v := fun p => bern p n h
  let w := fun p => (n:ℝ)*deltaH p n h
  have hc : Continuous w :=
    continuous_const.mul ((bern_continuous (n-1) (fun i => h (i+1))).sub
      (bern_continuous (n-1) h))
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=δ) (b:=1-δ)
      (u:=fun p : ℝ => p-1/2) (u':=fun _ => 1) (v:=v) (v':=w)
      (fun x _ => (hasDerivAt_id' x).sub_const _) (fun x _ => bern_derivative x n h)
      intervalIntegrable_const (hc.intervalIntegrable _ _)
  have he (p : ℝ) : (p-1/2)*deriv (fun t => tilted p t zs h) 0 =
      (-z)*((p-1/2)*w p) := by
    rw [(tilt_derivative p zs h).deriv,hz]
    unfold w n
    ring
  simp only [one_mul] at hb
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hb]
  unfold v n
  have hn : 0 < 1-2*δ := by linarith
  rw [div_eq_iff hn.ne', mul_assoc, sub_mul _ _ (1-2*δ), div_mul_cancel₀ _ hn.ne']
  ring


/-- Integrated loss of every constant decoder on a surviving common-value cell. -/
theorem cell_loss (a b y : ℝ) :
    (∫ x in a..b, (x-y)^2) = (b-a)^3/12 + (b-a)*(y-(a+b)/2)^2 := by
  have h := intervalIntegral.integral_comp_add_right (a:=a) (b:=b) (fun x : ℝ => x^2) (-y)
  simp only [← sub_eq_add_neg] at h
  rw [h,integral_pow]
  norm_num
  ring

theorem cell_minimum (a b y : ℝ) (h : a ≤ b) :
    (∫ x in a..b, (x-(a+b)/2)^2) = (b-a)^3/12 ∧
    (b-a)^3/12 ≤ ∫ x in a..b, (x-y)^2 := by
  rw [cell_loss,cell_loss]
  constructor
  · simp
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

end Dropout

#print axioms Dropout.at_zero
#print axioms Dropout.tilt_derivative
#print axioms Dropout.bern_derivative
#print axioms Dropout.bern_continuous
#print axioms Dropout.count_identity
#print axioms Dropout.cell_loss
#print axioms Dropout.cell_minimum
