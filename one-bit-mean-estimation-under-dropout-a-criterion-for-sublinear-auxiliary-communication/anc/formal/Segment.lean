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

/-- An affine table across a block cannot fit three levels in the
    presence of a left-right count imbalance. -/
theorem segment_three (a b c h t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (fit : b = (1-t)*a+t*c) :
    (2*t-1)^2*h^2 ≤ 8*(a^2+(b-h)^2+(c-2*h)^2) := by
  have hj : ((1-t)*a+t*(c-2*h))^2 ≤ a^2+(c-2*h)^2 := by
    have h1 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (a-(c-2*h)))
    nlinarith [mul_nonneg ht (sq_nonneg a),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (c-2*h))]
  have hi := sq_nonneg ((1-t)*a+t*(c-2*h)+(b-h))
  rw [fit] at hi ⊢
  nlinarith [sq_nonneg a, sq_nonneg (c-2*h), sq_nonneg ((1-t)*a+t*c-h)]

/-- Paley-Zygmund for a finite probability law, including signed observations. -/
theorem segment_pz (I : Finset ℕ) (p x : ℕ → ℝ) (v C : ℝ)
    (hv : 0 < v) (hp : ∀ i ∈ I, 0 ≤ p i)
    (mass : ∑ i ∈ I, p i = 1) (mean : ∑ i ∈ I, p i * x i = v)
    (sq : ∑ i ∈ I, p i * x i^2 ≤ C*v^2)
    (hc : 2 ≤ C) :
    1 ≤ 4*C*∑ i ∈ I, (if v ≤ 2*x i then p i else 0) := by
  have hh : ∀ i ∈ I, 2*v*C*(2*p i*x i-v*p i) ≤
      p i*x i^2 + (2*v*C)^2*(if v ≤ 2*x i then p i else 0) := by
    intro i hi
    have hn := hp i hi
    split
    · nlinarith [mul_nonneg hn (sq_nonneg (x i-2*v*C)),
        mul_nonneg (mul_nonneg hn (sq_nonneg v)) (show 0 ≤ C by linarith)]
    · rename_i h
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) hn
      have hs : 2*p i*x i-v*p i ≤ 0 := by linarith
      have hC : 0 ≤ C := by linarith
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs) (by simp; positivity)
  have h1 :
    2*v*C*(2*(∑ i ∈ I, p i*x i)-v*∑ i ∈ I, p i)
        ≤ ∑ i ∈ I, p i*x i^2 + (2*v*C)^2*∑ i ∈ I, (if v ≤ 2*x i then p i else 0) := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_le_sum (fun i hi => by convert hh i hi using 1; ring)
  rw [mean,mass] at h1
  have hz : 0 < v^2*C := mul_pos (by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ hz
  nlinarith [sq]
 

theorem segment_sign_step (x : ℝ) :
    ((x+1)^2+(x-1)^2)/2 = x^2+1 ∧
    ((x+1)^4+(x-1)^4)/2 = x^4+6*x^2+1 := by
  constructor <;> ring

theorem segment_fourth (v w : ℝ) (hw : w ≤ 3*v^2) :
    w+6*v+1 ≤ 3*(v+1)^2 := by nlinarith

theorem segment_pair (l pos : ℝ) (hl : 1 < l)
    (ha : l ≤ 4*pos) (hb : 4*pos ≤ 3*l) :
    3*l*(l-1) ≤ 16*pos*(l-pos) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem segment_rate (H m z rho E : ℝ) (hp : 0 < m) (hr : 0 ≤ rho)
    (hm : m ≤ 768*H) (hz : rho*m ≤ 32*z^2)
    (he : H^2*z^2 ≤ 192*m^2*E) :
    rho*H ≤ 4718592*E := by
  have hh : 0 ≤ H := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ rho*m*H by positivity),
     mul_le_mul_of_nonneg_left hz (sq_nonneg H)]

theorem segment_pool (B K good cut E H rho : ℝ)
    (hB : B = 1536*K) (hg : B ≤ 768*good) (hc : cut ≤ K)
    (hr : 0 ≤ rho) (hh : 0 ≤ H)
    (he : (good-cut)*rho*H ≤ 4718592*E) :
    B*rho*H ≤ 7247757312*E := by
  nlinarith [mul_le_mul_of_nonneg_right (show B ≤ 1536*(good-cut) by linarith)
    (mul_nonneg hr hh)]


/-- Clipped provisional interpolation, including an empty block. -/
theorem segment_interpolate (m H a t : ℝ) (hh : 0 < H)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (H*(a-t))^2 ≤ 4*((m*a-t*m)^2+(m-H)^2) := by
  by_cases h : H ≤ 2*m
  · have hx : H^2 ≤ 4*m^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (a-t)),sq_nonneg (m-H)]
  · have hx : (a-t)^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-a+t by linarith) (show 0 ≤ 1+a-t by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg H), sq_nonneg (m*a-t*m)]

theorem segment_resolve (p x z gap : ℝ)
    (h : |z-p| ≤ gap) :
    (z-x)^2 ≤ 2*(p-x)^2 + 2*gap^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  nlinarith [sq_nonneg ((z-p)-(p-x)),
    mul_nonneg (show 0 ≤ gap-(z-p) by linarith) (show 0 ≤ gap+(z-p) by linarith)]

theorem segment_envelope (a b x y z : ℝ)
    (ha : a ≤ y) (hb : y ≤ b) (hx : x ≤ z) (hz : z ≤ x+1) :
    (y-z)^2 ≤ 2*((a-x)^2+(b-(x+1))^2)+2 := by
  rcases le_total y z with h|h
  · nlinarith [sq_nonneg (a-x+1), sq_nonneg (b-(x+1)),
      mul_nonneg (show 0 ≤ x+1-a-(z-y) by linarith) (show 0 ≤ x+1-a+(z-y) by linarith)]
  · nlinarith [sq_nonneg (b-(x+1)-1), sq_nonneg (a-x),
      mul_nonneg (show 0 ≤ b-x-(y-z) by linarith) (show 0 ≤ b-x+(y-z) by linarith)]

end Dropout

#print axioms Dropout.segment_three
#print axioms Dropout.segment_pz
#print axioms Dropout.segment_sign_step
#print axioms Dropout.segment_fourth
#print axioms Dropout.segment_pair
#print axioms Dropout.segment_rate
#print axioms Dropout.segment_pool
#print axioms Dropout.segment_interpolate
#print axioms Dropout.segment_resolve
#print axioms Dropout.segment_envelope
