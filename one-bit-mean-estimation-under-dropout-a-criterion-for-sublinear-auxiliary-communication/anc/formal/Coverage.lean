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

/-- Use zero-based occupied ranks. Count r chooses rank r-1 with
    probability r/m, or rank r otherwise. Out-of-range values have
    coefficient zero. -/
def interp (f : ℕ → ℝ) (m r : ℕ) :=
  ((r:ℝ)*f (r-1)+((m:ℝ)-r)*f r)/m

theorem rank_average (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ r ∈ range (m+1), interp f m r)/((m:ℝ)+1) =
      (∑ r ∈ range m, f r)/(m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  unfold interp
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_add_distrib,sum_range_succ',sum_range_succ (fun r => ((m:ℝ)-r)*f r)]
  simp only [Nat.cast_zero,zero_mul,sub_self,add_zero,Nat.add_sub_cancel,Nat.cast_add_one]
  rw [← sum_add_distrib]
  have h (r : ℕ) : ((r:ℝ)+1)*f r+((m:ℝ)-r)*f r = ((m:ℝ)+1)*f r := by ring
  simp_rw [h]
  rw [← mul_sum]
  field_simp

theorem rank_interlace (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (f : ℕ → ℝ) (hf : Monotone f) :
    interp f m r ≤ f r ∧ f r ≤ interp f m (r+1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hmr : (r:ℝ)+1 ≤ m := by exact_mod_cast hr
  unfold interp
  rw [Nat.add_sub_cancel,Nat.cast_add_one,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hf (show r-1 ≤ r by omega)) (Nat.cast_nonneg (α:=ℝ) r)]
  · nlinarith [mul_le_mul_of_nonneg_left (hf (show r ≤ r+1 by omega)) (sub_nonneg.mpr hmr)]

/-- A Kolmogorov bound suffices for the interpolated table. -/
theorem cdf_sum (a f : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ range (m+1), a r * f r) =
    (∑ r ∈ range (m+1), a r)*f m -
    ∑ i ∈ range m, (∑ r ∈ range (i+1), a r)*(f (i+1)-f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun r => a r*f r),sum_range_succ a (m+1),
        sum_range_succ (fun i => (∑ r ∈ range (i+1), a r)*(f (i+1)-f i)) m,ih]
    ring

theorem cdf_transfer (a f : ℕ → ℝ) (m : ℕ) (b : ℝ)
    (hm : ∑ r ∈ range (m+1), a r = 0)
    (hc : ∀ i ∈ range m, |∑ r ∈ range (i+1), a r| ≤ b)
    (hf : ∀ i ∈ range m, f i ≤ f (i+1)) :
    |∑ r ∈ range (m+1), a r * f r| ≤ b*(f m-f 0) := by
  rw [cdf_sum,hm,zero_mul,zero_sub,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i) (hi : i ∈ range m) :
      |(∑ r ∈ range (i+1), a r)*(f (i+1)-f i)| ≤ b*(f (i+1)-f i) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf i hi))]
    exact mul_le_mul_of_nonneg_right (hc i hi) (sub_nonneg.mpr (hf i hi))
  exact (sum_le_sum h).trans (by rw [← mul_sum, sum_range_sub])

theorem count_atom (m p d l r : ℝ) (hm : 0 < m) (hp : 0 ≤ p) (hd : d ≤ 1/4)
    (hl : l ≤ 1) (hr : r ≤ 1)
    (he : m*((1-2*d)*p) ≤ l+r) : p ≤ 4/m := by
  rw [le_div_iff₀ hm]
  nlinarith [mul_nonneg (mul_nonneg hm.le hp) (show 0 ≤ 1/4-d by linarith)]

theorem diffuse_ratio (m b k theta p : ℝ) (hm : 0 < m) (hb : 1 ≤ b)
    (hk : 0 ≤ k) (ht : b ≤ theta*m) (hp : p ≤ 4/m) :
    p*k*(b+1) ≤ 8*k*theta := by
  rw [le_div_iff₀ hm] at hp
  have h : p*(b+1) ≤ 8*theta := by
    rcases le_total p 0 with hh|hh
    · have ht' : 0 < theta := by nlinarith
      nlinarith
    have hx := mul_le_mul_of_nonneg_left (show b+1 ≤ 2*theta*m by linarith) hh
    have ht' : 0 ≤ theta := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hp ht']
  nlinarith [mul_le_mul_of_nonneg_right h hk]

theorem empty_test (k w : ℝ) (_hk : 0 < k) (hw : 1/4 ≤ w) :
    (1/4:ℝ)*4+w*(-1/w)=0 ∧
    (1/4:ℝ)*4*(k/2)=k/2 ∧
    (1/4:ℝ)*4^2+w*(-1/w)^2 ≤ 8 := by
  have hp : 0 < w := by linarith
  refine ⟨by field_simp; ring,by ring,?_⟩
  field_simp
  linarith

/-- Bins for the P label, indexed by all attainable pairs (r,h).
    a is the transported target mass γ_r ω_r(h). In particular ties
    are merged before this inequality. -/
theorem transport_weight {ι : Type*} (I : Finset ι) (p a : ι → ℝ)
    (z H : ℝ) (hp : ∀ i ∈ I, 0 < p i)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ht : ∑ i ∈ I, a i = 1)
    (hb : ∀ i ∈ I, a i ≤ H*p i) :
    let W := fun i => 4*z*a i/p i
    (∀ f : ι → ℝ, (1/4:ℝ)*(∑ i ∈ I, p i*(W i*f i)) =
       z*(∑ i ∈ I, a i*f i)) ∧
    (∑ i ∈ I, p i*|W i|) = 4*|z| ∧
    (1/4:ℝ)*(∑ i ∈ I, p i*(W i)^2) ≤ 4*z^2*H := by
  intro W
  have h1 (i) (hi : i ∈ I) : p i * W i = 4*z*a i := by
    have := hp i hi
    unfold W
    field_simp
  refine ⟨?_,?_,?_⟩
  · intro f
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc (p i),h1 i hi]
    ring
  · calc
      _ = ∑ i ∈ I, 4*|z| *a i := by
        apply sum_congr rfl
        intro i hi
        rw [← abs_of_pos (hp i hi),← abs_mul, h1 i hi,abs_mul,abs_mul,
          abs_of_nonneg (ha i hi),abs_of_pos (by norm_num : (0:ℝ)<4)]
      _ = _ := by rw [← mul_sum,ht,mul_one]
  · rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ I, 4*z^2*H*a i := by
        apply sum_le_sum
        intro i hi
        have h := hp i hi
        have ha' := ha i hi
        have hh := mul_le_mul_of_nonneg_left (hb i hi)
          (show 0 ≤ z^2*a i by positivity)
        unfold W
        field_simp
        nlinarith
      _ = _ := by rw [← mul_sum,ht,mul_one]

theorem transport_target {ι : Type*} (I : Finset ι) (a h y : ι → ℝ)
    (k z : ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (ht : ∑ i ∈ I, a i = 1)
    (hy : ∀ i ∈ I, |y i - h i| ≤ 1)
    (hh : |(∑ i ∈ I, a i*h i) - (k*z+(k+1)/2)| ≤ 2) :
    |z*(∑ i ∈ I, a i*y i)-z*k/2-k*z^2| ≤ 4*|z| := by
  have he : |(∑ i ∈ I, a i*y i)-(∑ i ∈ I, a i*h i)| ≤ 1 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ ht.le
    apply sum_le_sum
    intro i hi
    rw [← mul_sub,abs_mul,abs_of_nonneg (ha i hi)]
    exact (mul_le_mul_of_nonneg_left (hy i hi) (ha i hi)).trans (by simp)
  rw [show z*(∑ i ∈ I, a i*y i)-z*k/2-k*z^2 =
    ((∑ i ∈ I, a i*y i)-k/2-k*z)*z by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨h1,h2⟩ := abs_le.mp hh
  obtain ⟨h3,h4⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Dropout

#print axioms Dropout.rank_average
#print axioms Dropout.rank_interlace
#print axioms Dropout.cdf_sum
#print axioms Dropout.cdf_transfer
#print axioms Dropout.count_atom
#print axioms Dropout.diffuse_ratio
#print axioms Dropout.empty_test
#print axioms Dropout.transport_weight
#print axioms Dropout.transport_target
