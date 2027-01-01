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
/-- Poisson-binomial table. p is a common location and each offset may differ. -/
def law (p : ℝ) : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | c::cs, f => (1-(p+c))*law p cs f + (p+c)*law p cs (fun j => f (j+1))

def slope (p : ℝ) : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, f => (1-(p+c))*slope p cs f + (p+c)*slope p cs (fun j => f (j+1))
      + (law p cs (fun j => f (j+1)) - law p cs f)

theorem law_deriv (p : ℝ) (cs : List ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun r => law r cs f) (slope p cs f) p := by
  induction cs generalizing f with
  | nil => simpa [law,slope] using hasDerivAt_const p (f 0)
  | cons c cs ih =>
    have h := (hasDerivAt_id' p).add_const c
    have hs := ((h.const_sub 1).mul (ih f)).add (h.mul (ih (fun j => f (j+1))))
    simp only [law,slope]
    convert hs using 1
    ring

theorem law_cont (cs : List ℝ) (f : ℕ → ℝ) :
    Continuous (fun p => law p cs f) :=
  continuous_iff_continuousAt.mpr fun p => (law_deriv p cs f).continuousAt

theorem slope_cont (cs : List ℝ) (f : ℕ → ℝ) :
    Continuous (fun p => slope p cs f) := by
  induction cs generalizing f with
  | nil => exact continuous_const
  | cons c cs ih =>
    simp only [slope]
    have hp : Continuous (fun p : ℝ => p+c) := continuous_id.add continuous_const
    exact (((continuous_const.sub hp).mul (ih f)).add
      (hp.mul (ih (fun j => f (j+1))))).add ((law_cont cs _).sub (law_cont cs f))

theorem law_sub (p : ℝ) (cs : List ℝ) (f g : ℕ → ℝ) :
    law p cs f - law p cs g = law p cs (fun i => f i - g i) := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [law]
    rw [← ih f g, ← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem law_mono (p : ℝ) (cs : List ℝ) (hp : ∀ c ∈ cs, 0 ≤ p+c ∧ p+c ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) : law p cs f ≤ law p cs g := by
  induction cs generalizing f g with
  | nil => exact h 0
  | cons c cs ih =>
    obtain ⟨ha,hb⟩ := hp c (by simp)
    have hh := ih (fun t ht => hp t (List.mem_cons_of_mem c ht))
    rw [law,law]
    exact add_le_add (mul_le_mul_of_nonneg_left (hh f g h) (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left (hh _ _ (fun i => h (i+1))) ha)

theorem law_const (p : ℝ) (cs : List ℝ) (a : ℝ) :
    law p cs (fun _ => a) = a := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [law,ih]; ring

/-- Every partial derivative dominates the mass of one count if
    both neighboring increments of f are at least one there. -/
theorem slope_mass (p : ℝ) (cs : List ℝ) (hp : ∀ c ∈ cs, 0 ≤ p+c ∧ p+c ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ i, g i ≤ f (i+1)-f i ∧ g (i+1) ≤ f (i+1)-f i) :
    (cs.length:ℝ)*law p cs g ≤ slope p cs f := by
  induction cs generalizing f g with
  | nil => simp [slope]
  | cons c cs ih =>
    obtain ⟨ha,hb⟩ := hp c (by simp)
    have ht := fun t ht => hp t (List.mem_cons_of_mem c ht)
    have hh := ih ht
    let d := fun i => f (i+1)-f i
    have h1 : law p cs g ≤ law p cs d := law_mono _ _ ht g d (fun i => (h i).1)
    have h2 : law p cs (fun i => g (i+1)) ≤ law p cs d :=
      law_mono _ _ ht _ d (fun i => (h i).2)
    have hm := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb))
        (mul_le_mul_of_nonneg_left h2 ha)
    have hn := add_le_add (mul_le_mul_of_nonneg_left (hh f g h) (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left (hh (fun i => f (i+1)) (fun i => g (i+1))
        (fun i => h (i+1))) ha)
    rw [List.length_cons,Nat.cast_add_one,law,slope,law_sub]
    unfold d at hm
    linarith

theorem integrated_atom (cs : List ℝ) (r : ℕ) (a b : ℝ) (hab : a ≤ b)
    (hp : ∀ x ∈ Set.Icc a b, ∀ c ∈ cs, 0 ≤ x+c ∧ x+c ≤ 1) :
    (cs.length:ℝ)*(∫ x in a..b, law x cs (fun i => if i=r then 1 else 0)) ≤ 2 := by
  let f := fun i : ℕ => (if r ≤ i then (1:ℝ) else 0)+(if r < i then 1 else 0)
  let g := fun i : ℕ => if i=r then (1:ℝ) else 0
  have he (i : ℕ) : g i ≤ f (i+1)-f i ∧ g (i+1) ≤ f (i+1)-f i := by
    unfold f g
    split_ifs <;> first | omega | norm_num
  have hl : 0 ≤ law a cs f := by
    rw [← law_const a cs 0]
    apply law_mono _ _ (hp a ⟨le_rfl,hab⟩)
    intro i
    unfold f
    split_ifs <;> norm_num
  have hu : law b cs f ≤ 2 := by
    rw [← law_const b cs 2]
    apply law_mono _ _ (hp b ⟨hab,le_rfl⟩)
    intro i
    unfold f
    split_ifs <;> norm_num
  have hd : IntervalIntegrable (fun p => slope p cs f) volume a b := (slope_cont cs f).intervalIntegrable a b
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => law x cs f) (fun x _ => law_deriv x cs f) hd
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (law_cont cs g)).intervalIntegrable _ _) hd
    (fun x hx => slope_mass x cs (hp x hx) f g he)) ?_
  rw [ht]
  linarith

/-- For a fixed tilt, integrate the common-location component by parts.
    f is the count-table expectation, g its partial p derivative, D its
    partial tilt derivative, and L the zero-sum pair correction. -/
theorem tilt_ibp (f g D L : ℝ → ℝ) (a z : ℝ)
    (ha : a < 1/2)
    (hd : ∀ p, HasDerivAt f (g p) p)
    (hg : Continuous g) (hc : Continuous L)
    (he : ∀ p, D p = -z*g p - L p) :
    (∫ p in a..1-a, (p-1/2)*D p)/(1-2*a) =
      z*((∫ p in a..1-a, f p)/(1-2*a) - (f a+f (1-a))/2) -
        (∫ p in a..1-a, (p-1/2)*L p)/(1-2*a) := by
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=1-a)
      (u:=fun p : ℝ => p-1/2) (u':=fun _ => 1) (v:=f) (v':=g)
      (fun x _ => (hasDerivAt_id' x).sub_const _) (fun x _ => hd x)
      intervalIntegrable_const (hg.intervalIntegrable _ _)
  simp only [one_mul] at hb
  have hn : 0 < 1-2*a := by linarith
  have eq (p : ℝ) : (p-1/2)*D p =
      (-z)*((p-1/2)*g p)-(p-1/2)*L p := by rw [he];ring
  have hu : Continuous (fun p : ℝ => p-1/2) := continuous_id.sub continuous_const
  have hf1 : IntervalIntegrable (fun x => (-z)*((x-1/2)*g x)) volume a (1-a) :=
    (continuous_const.mul (hu.mul hg)).intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun x => (x-1/2)*L x) volume a (1-a) :=
    (hu.mul hc).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_sub hf1 hf2,intervalIntegral.integral_const_mul,hb]
  rw [div_eq_iff hn.ne',sub_mul _ _ (1-2*a),div_mul_cancel₀ _ hn.ne',
    mul_assoc z,sub_mul _ _ (1-2*a),div_mul_cancel₀ _ hn.ne']
  ring

theorem tilt_step (f D : ℝ → ℝ) (p t : ℝ) (ht : 0 < t)
    (hd : ∀ x, HasDerivAt f (D x) x) (hc : Continuous D) :
    ((2*(p-1/2)/t)*f t + (-2*(p-1/2)/t)*f 0)/2 =
      (∫ x in (0:ℝ)..t, (p-1/2)*D x)/t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (f:=f) (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,h]
  field_simp
  ring

/-- Error for a bounded monotone rank table once the shifted iid
    integrals have sandwiched its truncated integral. -/
theorem strip_error (k w full part : ℝ) (hd : (1-w)*k ≤ 2)
    (hl : w*part ≤ full) (hr : w*(k-part) ≤ k-full)
    (hp : 0 ≤ part) (hq : part ≤ k) (h1 : w ≤ 1) :
    |part-full| ≤ 2 := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h1)]

end Dropout

#print axioms Dropout.law_deriv
#print axioms Dropout.law_cont
#print axioms Dropout.slope_cont
#print axioms Dropout.law_sub
#print axioms Dropout.law_mono
#print axioms Dropout.law_const
#print axioms Dropout.slope_mass
#print axioms Dropout.integrated_atom
#print axioms Dropout.tilt_ibp
#print axioms Dropout.tilt_step
#print axioms Dropout.strip_error
