import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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

/-- Potential for the two tails with u=t². -/
def budget (m u : ℝ) : ℝ :=
  if m*u ≤ 1 then 4/3*m^2*u else 3*m-1/(3*u)

theorem budget_nonneg (m u : ℝ) (hu : 0 < u) : 0 ≤ budget m u := by
  unfold budget
  split
  · positivity
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith

theorem budget_le (m u : ℝ) (hm : 0 ≤ m) (hu : 0 < u) : budget m u ≤ 3*m := by
  unfold budget
  split
  · rename_i h
    nlinarith [mul_le_mul_of_nonneg_left h hm]
  · exact sub_le_self _ (by positivity)

theorem budget_step (m u : ℝ) (_hm : 0 ≤ m) (hu : 0 < u) :
    min (m^2*u) (1/u) + budget m (u/4) ≤ budget m u := by
  by_cases h : m*u ≤ 1
  · have h' : m*(u/4) ≤ 1 := by linarith
    simp only [budget,ite_eq_left h',ite_eq_left h]
    linarith [min_le_left (m^2*u) (1/u)]
  · apply le_trans (add_le_add_left (min_le_right (m^2*u) (1/u)) _)
    unfold budget
    rw [ite_eq_right h]
    split
    · rename_i hh
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ m*u-1 by linarith) (show 0 ≤ 4-m*u by linarith)]
    · field_simp
      linarith

theorem dyadic_bound (m u : ℝ) (hm : 0 ≤ m) (hu : 0 < u) (F : ℕ) :
    (∑ j ∈ range F, min (m^2*(u/4^j)) (1/(u/4^j))) ≤ 3*m := by
  apply le_trans _ (budget_le m u hm hu)
  induction F generalizing u with
  | zero => simpa using budget_nonneg m u hu
  | succ F ih =>
    rw [sum_range_succ',pow_zero,div_one,add_comm]
    have hd : ∀ j : ℕ, u/4^(j+1) = u/4/4^j := by
      intro j
      rw [pow_succ]
      ring
    simp only [hd]
    exact (add_le_add_right (ih (u/4) (by positivity)) _).trans (budget_step m u hm hu)

/-- The residual argument only uses a first moment after the two conditional estimates. -/
theorem residual {Ω : Type} (A : Finset Ω) (p m : Ω → ℝ) (u C k : ℝ)
    (F : ℕ) (err : Ω → ℕ → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x) (hm : ∀ x ∈ A, 0 ≤ m x) (hu : 0 < u) (hc : 0 ≤ C)
    (hfirst : ∑ x ∈ A, p x * m x ≤ 2*k)
    (he : ∀ x ∈ A, ∀ i ∈ range F, err x i ≤ C * min ((m x)^2*(u/4^i)) (1/(u/4^i))) :
    ∑ x ∈ A, p x * ∑ i ∈ range F, err x i ≤ 6*C*k := by
  calc
    _ ≤ (3*C) * ∑ x ∈ A, p x * m x := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have h := sum_le_sum (he x hx)
      rw [← mul_sum] at h
      have hh := h.trans (mul_le_mul_of_nonneg_left (dyadic_bound (m x) u (hm x hx) hu F) hc)
      convert mul_le_mul_of_nonneg_left hh (hp x hx) using 1
      ring
    _ ≤ _ := by nlinarith

/-- If cumulative weights below each dyadic scale are bounded by 16 times
    the current width, the square costs at most 64 times the weighted l1 sum. -/
theorem scale_square (f w : ℕ → ℝ) (h : ∀ j, |f j| ≤ 16*w j)
    (hw : ∀ j, ∑ i ∈ range j, w i ≤ w j) (J : ℕ) :
    (∑ i ∈ range J, f i)^2 ≤ 64 * ∑ i ∈ range J, w i * |f i| := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ]
    have hs : |∑ i ∈ range j, f i| ≤ 16*w j := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hb := sum_le_sum (s:=range j) (fun i _ => h i)
      rw [← mul_sum] at hb
      exact hb.trans (by linarith [hw j])
    have hc := le_trans (le_abs_self ((∑ i ∈ range j, f i)*f j))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg (f j)) :
        |(∑ i ∈ range j, f i)*f j| ≤ 16*w j*|f j|)
    have hh := mul_le_mul_of_nonneg_right (h j) (abs_nonneg (f j))
    rw [← sq, sq_abs] at hh
    nlinarith [sq_nonneg (f j)]

theorem dyadic_prefix (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ∑ i ∈ range j, a*2^i ≤ a*2^j := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [sum_range_succ,pow_succ]
    linarith

/-- L² control of the entire shared-location sum, with no independence assumption. -/
theorem reference_energy {Ω : Type} (A : Finset Ω) (p : Ω → ℝ) (f : ℕ → Ω → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (J : ℕ) (q : ℕ → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x)
    (hmax : ∀ i, ∀ x ∈ A, |f i x| ≤ 16*(a*2^i))
    (hl1 : ∀ i ∈ range J, ∑ x ∈ A, p x * |f i x| ≤ 2*q i) :
    ∑ x ∈ A, p x * (∑ i ∈ range J, f i x)^2 ≤
      128 * ∑ i ∈ range J, (a*2^i)*q i := by
  calc
    _ ≤ ∑ x ∈ A, ∑ i ∈ range J, 64*(a*2^i)*(p x*|f i x|) := by
      apply sum_le_sum
      intro x hx
      have h := scale_square (fun i => f i x) (fun i => a*2^i) (fun i => hmax i x hx)
        (dyadic_prefix a ha) J
      refine (mul_le_mul_of_nonneg_left h (hp x hx)).trans (le_of_eq ?_)
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      convert mul_le_mul_of_nonneg_left (hl1 i hi) (show (0:ℝ) ≤ 64*(a*2^i) by positivity) using 1
      ring


/-- General weighted Cauchy inequality via nonnegativity of a square.
    The point weights may be unnormalized. -/
theorem weighted_cs {Ω : Type} (A : Finset Ω) (p f g : Ω → ℝ) (hp : ∀ x ∈ A, 0 ≤ p x) :
    (∑ i ∈ A, p i * (f i*g i))^2 ≤ (∑ i ∈ A, p i*(f i)^2)*(∑ i ∈ A, p i*(g i)^2) := by
  let a := ∑ i ∈ A, p i*(f i)^2
  let b := ∑ i ∈ A, p i*(g i)^2
  let c := ∑ i ∈ A, p i*(f i*g i)
  have ha : 0 ≤ a := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hb : 0 ≤ b := sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have h : 0 ≤ a*b^2 - b*c^2 := by
    calc
      _ ≤ ∑ i ∈ A, p i*(b*f i-c*g i)^2 :=
        sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
      _ = a*b^2 - b*c^2 := by
        have hz : a*b^2-b*c^2 = a*b^2-c*(2*b*c)+b*c^2 := by ring
        rw [hz]
        change _ = (∑ i ∈ A, p i*(f i)^2)*b^2 -
          (∑ i ∈ A, p i*(f i*g i))*(2*b*c)+(∑ i ∈ A, p i*(g i)^2)*c^2
        rw [sum_mul,sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
  rcases hb.eq_or_lt with e|e
  · have hc : c = 0 := by
      apply sum_eq_zero
      intro i hi
      have hh : p i*(g i)^2 ≤ b := single_le_sum (f:= fun j => p j*(g j)^2)
        (fun j hj => mul_nonneg (hp j hj) (sq_nonneg _)) hi
      have hz : p i*(g i)^2 = 0 := le_antisymm (hh.trans e.ge)
        (mul_nonneg (hp i hi) (sq_nonneg _))
      rcases mul_eq_zero.mp hz with h1|h2
      · simp [h1]
      · simp [sq_eq_zero_iff.mp h2]
    change c^2 ≤ a*b
    rw [hc,←e]; simp
  · apply le_of_mul_le_mul_left _ e
    change b*c^2 ≤ b*(a*b)
    linarith

theorem reference_error {Ω : Type} (A : Finset Ω) (p e : Ω → ℝ) (f : ℕ → Ω → ℝ)
    (a R : ℝ) (ha : 0 ≤ a) (J : ℕ) (q : ℕ → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x)
    (hmax : ∀ i, ∀ x ∈ A, |f i x| ≤ 16*(a*2^i))
    (hl1 : ∀ i ∈ range J, ∑ x ∈ A, p x * |f i x| ≤ 2*q i)
    (hr : ∑ x ∈ A, p x * (e x)^2 ≤ 2*R) :
    (∑ x ∈ A, p x * (e x * ∑ i ∈ range J, f i x))^2 ≤
      (2*R) * (128 * ∑ i ∈ range J, (a*2^i)*q i) := by
  have hy := sum_nonneg (s:=A) (f:=fun x => p x * (e x)^2)
    (fun x hx => mul_nonneg (hp x hx) (sq_nonneg _))
  refine (weighted_cs A p e (fun x => ∑ i ∈ range J, f i x) hp).trans ?_
  exact mul_le_mul hr (reference_energy A p f a ha J q hp hmax hl1)
    (sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) (hy.trans hr)


open MeasureTheory

/-- Eq. (18), continuous translation for one cell and fixed remaining randomness.
    L = s-k, B = s-1, d = h-1. The right endpoint is a Lebesgue null set. -/
theorem translate_cell (L B d : ℝ) (hL : 0 < L) (hd : 0 ≤ d) (hb : L+d ≤ B)
    (e D : ℝ → ℝ) :
    (∫ u in (0:ℝ)..L, e (u+d) * D u) / L =
    (∫ v in Set.Ioc (0:ℝ) B, (B/L) *
       (Set.Ioc d (L+d)).indicator (fun x => e x * D (x-d)) v) / B := by
  have hB : 0 < B := by linarith
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hd hb)]
  have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=L)
    (fun x => e x * D (x-d)) d
  simp only [add_sub_cancel_right,zero_add] at h
  rw [intervalIntegral.integral_of_le (show d ≤ L+d by linarith)] at h
  rw [h]
  field_simp

/-- The reference energy inequality on an arbitrary measure space. -/
theorem energy_general {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a) (J : ℕ) (q : ℕ → ℝ)
    (hi : ∀ i ∈ range J, Integrable (f i) μ)
    (hmax : ∀ i x, |f i x| ≤ 16*(a*2^i))
    (hl1 : ∀ i ∈ range J, ∫ x, |f i x| ∂μ ≤ 2*q i)
    (hs : Integrable (fun x => (∑ i ∈ range J, f i x)^2) μ) :
    (∫ x, (∑ i ∈ range J, f i x)^2 ∂μ) ≤
      128 * ∑ i ∈ range J, (a*2^i)*q i := by
  have hu : ∀ i ∈ range J, Integrable (fun x => (a*2^i)*|f i x|) μ :=
    fun i h => (hi i h).abs.const_mul _
  calc
    _ ≤ ∫ x, 64 * ∑ i ∈ range J, (a*2^i)*|f i x| ∂μ := by
      apply integral_mono hs ((integrable_finsetSum _ hu).const_mul 64)
      intro x
      exact scale_square (fun j => f j x) (fun i => a*2^i)
        (fun i => hmax i x) (dyadic_prefix a ha) J
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ hu,mul_sum,mul_sum]
      apply sum_le_sum
      intro i hi'
      rw [integral_const_mul]
      have ht := mul_le_mul_of_nonneg_left (hl1 i hi') (show 0 ≤ a*2^i by positivity)
      linarith

/-- Cauchy–Schwarz in the precise form used after the energy bound. -/
theorem error_general {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e F : Ω → ℝ) (A B : ℝ)
    (he : Integrable (fun x => (e x)^2) μ) (hf : Integrable (fun x => (F x)^2) μ)
    (hc : Integrable (fun x => e x * F x) μ)
    (hA : (∫ x, (e x)^2 ∂μ) ≤ A) (hB : (∫ x, (F x)^2 ∂μ) ≤ B) :
    (∫ x, e x * F x ∂μ)^2 ≤ A*B := by
  let c := ∫ x, e x * F x ∂μ
  have hb : 0 ≤ B := le_trans (integral_nonneg (fun _ => sq_nonneg _)) hB
  have aux (t : ℝ) : 0 ≤ A - 2*t*c + t^2*B := by
    have hi := hc.const_mul (2*t)
    have h := integral_nonneg (μ:=μ)
      (f:=fun x => (e x)^2 - (2*t)*(e x*F x) + t^2*(F x)^2)
      (fun x => by change 0 ≤ (e x)^2 - (2*t)*(e x*F x) + t^2*(F x)^2; nlinarith [sq_nonneg (e x - t*F x)])
    have hd : Integrable (fun x => (e x)^2 - (2*t)*(e x*F x)) μ := he.sub hi
    rw [integral_add hd (hf.const_mul (t^2)), integral_sub he hi,
        integral_const_mul, integral_const_mul] at h
    unfold c
    linarith [mul_le_mul_of_nonneg_left hB (sq_nonneg t)]
  change c^2 ≤ A*B
  rcases hb.eq_or_lt with hz|hp
  · by_cases h : c=0
    · rw [h,← hz]; simp
    have heq : 2*((A+1)/(2*c))*c = A+1 := by field_simp
    have hn := aux ((A+1)/(2*c))
    rw [heq,← hz] at hn
    linarith
  · have h := aux (c/B)
    field_simp at h
    nlinarith

end Dropout

#print axioms Dropout.budget_nonneg
#print axioms Dropout.budget_le
#print axioms Dropout.budget_step
#print axioms Dropout.dyadic_bound
#print axioms Dropout.residual
#print axioms Dropout.scale_square
#print axioms Dropout.dyadic_prefix
#print axioms Dropout.reference_energy
#print axioms Dropout.weighted_cs
#print axioms Dropout.reference_error
#print axioms Dropout.translate_cell
#print axioms Dropout.energy_general
#print axioms Dropout.error_general
