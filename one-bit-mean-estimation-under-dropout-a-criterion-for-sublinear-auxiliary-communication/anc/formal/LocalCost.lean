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

/-- e is the block signal, b its test second moment, r the scaled
    local risk, t the signed target after cancellation. -/
theorem block_master {k e b r t : ℝ} (he : 0 < e)
    (ht : (k*e-t)^2 ≤ e/4) (hc : t^2 ≤ r*b) :
    k^2*e ≤ 1/2+2*r*(b/e) := by
  apply le_of_mul_le_mul_right _ he
  rw [add_mul,mul_assoc (2*r),div_mul_cancel₀ _ he.ne']
  nlinarith [sq_nonneg (k*e-2*t)]

theorem child_choice {q eL eR : ℝ} (hc : 1 ≤ 72*q+72*(eL+eR)) :
    1/144 ≤ q ∨ 1/288 ≤ eL ∨ 1/288 ≤ eR := by
  by_cases a : 1/144 ≤ q
  · exact .inl a
  by_cases b : 1/288 ≤ eL
  · exact .inr (.inl b)
  exact .inr (.inr (by linarith))

theorem half_ratio {k s e b r : ℝ} (hk : 1 ≤ k) (hs : s ≤ 3*k)
    (he : 1/288 ≤ e) (hr : 0 ≤ r)
    (hb : b ≤ (16+4*k)*e) (ht : k^2*e ≤ 1/2+2*r*(b/e)) :
    s ≤ 34560*(1+r) := by
  have h : b/e ≤ 20*k := by
    rw [div_le_iff₀ (by linarith : 0 < e)]
    nlinarith
  have hu : k^2/288 ≤ 1/2+40*r*k := by
    nlinarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_left he (sq_nonneg k)]
  have h' : k ≤ 11520*(1+r) := by
    apply le_of_mul_le_mul_right _ (show 0 < k by linarith)
    nlinarith
  linarith

/-- The mean square of a uniform sample, given its size. B is the
    population mean squared, V its variance, u=1-m/l. -/
theorem sampling_sandwich {m l B V u z2 : ℝ}
    (hm : 1 ≤ m) (hl : 2 ≤ l) (hml : m ≤ l)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hu : u=1-m/l)
    (hz : z2=B+((l-m)/(m*(l-1)))*V) :
    B ≤ z2 ∧ u*(B+V)/(m+1) ≤ z2 ∧ z2/m ≤ B/m + 2*V*(u/m^2) := by
  have hm' : 0 < m := by linarith
  have hl' : 0 < l := by linarith
  have hd : 0 < l-1 := by linarith
  have h0 : 0 ≤ u := by rw [hu]; exact sub_nonneg.mpr ((div_le_one hl').mpr hml)
  have h1 : u ≤ 1 := by rw [hu]; linarith [div_nonneg hm'.le hl'.le]
  have h2 : z2 = B + (l/(l-1))*(u/m)*V := by rw [hz,hu];field_simp
  have h3 : 1 ≤ l/(l-1) := (one_le_div hd).mpr (by linarith)
  have h4 : l/(l-1) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have h5 : B + u/m*V ≤ z2 := by
    rw [h2,mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ u/m*V by positivity)]
  have h6 : z2 ≤ B+2*(u/m*V) := by
    rw [h2,mul_assoc]
    linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ u/m*V by positivity)]
  have h7 : 0 ≤ u/m*V := by positivity
  refine ⟨by linarith,?_,?_⟩
  · refine le_trans ?_ h5
    rw [mul_add,add_div]
    apply add_le_add
    · rw [div_le_iff₀ (by positivity : 0 < m+1)]
      nlinarith
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hm' (by linarith)
  · refine (div_le_div_of_nonneg_right h6 hm'.le).trans (le_of_eq ?_)
    field_simp

theorem reciprocal_mix {B V e u v L : ℝ} (hL : 0 < L)
    (hb : B ≤ e) (hv : V*v ≤ e*L)
    (hu : u ≤ B*(4/L)+2*V*(24*v/L^2)) : u ≤ 52*e/L := by
  apply hu.trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb hL.le]

/-- D ≥ 1 is the chi-square cost including the constant one. -/
theorem profile_cost {e b u f s D L rho : ℝ} (he : 0 < e)
    (hL : 0 < L) (hL' : L ≤ 2*s) (hD : 1 ≤ D)
    (hu : u ≤ 52*e/L) (hf : f ≤ 24/L^2)
    (hb : b ≤ 16*e+4*(2*s*u+D*(2*e+8*f)))
    (hlo : rho ≤ 144*L*e) (hsize : 144 ≤ rho*s) :
    (b/e)*L ≤ 1232*D*s := by
  have hs : 0 < s := by linarith
  have hD0 : 0 < D := by linarith
  have h1 : 1 ≤ L*e*s := by nlinarith [mul_le_mul_of_nonneg_right hlo hs.le]
  have h2 : f*L ≤ 24*e*s := by
    have he' : f * L^2 ≤ 24 := (le_div_iff₀ (by positivity : 0 < L^2)).mp hf
    apply le_of_mul_le_mul_right _ hL
    nlinarith
  have h3 := (le_div_iff₀ hL).mp hu
  rw [div_mul_eq_mul_div,div_le_iff₀ he]
  linarith [mul_le_mul_of_nonneg_right hb hL.le,
     mul_le_mul_of_nonneg_left h2 hD0.le,
     mul_le_mul_of_nonneg_left h3 hs.le,
     mul_le_mul_of_nonneg_left hL' he.le,
     mul_le_mul_of_nonneg_left hL' (mul_nonneg hD0.le he.le),
     mul_le_mul_of_nonneg_right hD (mul_nonneg he.le hs.le)]

theorem fixed_profile_floor {s D b e r rho L : ℝ}
    (hs : 0 < s) (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hL : 0 < L) (hL' : L ≤ 2*s)
    (hlo : rho ≤ 144*L*e) (hb : b/e*L ≤ 1232*D*s)
    (ht : s^2*e ≤ 1/2+2*r*(b/e)) :
    rho*s ≤ 354816*D*(1+r) := by
  apply le_of_mul_le_mul_right _ hs
  linarith [mul_le_mul_of_nonneg_right hlo (sq_nonneg s),
    mul_le_mul_of_nonneg_right ht hL.le, mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_right hD hs.le]

/-- Varying active count. u^2 is h/e, where h is the average
    reciprocal squared number of cells after adding endpoints. -/
theorem variable_profile_floor {s D r t X A c u : ℝ}
    (_hs : 0 < s) (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hA : 1 ≤ A) (hra : r ≤ A)
    (ht : 1 ≤ t) (ht3 : t^3 = s^2)
    (hu : X*u^2 ≤ 12*A)
    (hc : c ≤ 24*D+16*s*u+128*D*u^2)
    (hm : X ≤ 1/2+2*r*c) :
    X ≤ 305*A*(D+t) := by
  have ha : 0 < A := by linarith
  have hd : 0 < D := by linarith
  have ht0 : 0 < t := by linarith
  by_cases hx : X ≤ 12*A*t
  · nlinarith [mul_pos ha hd, mul_pos ha ht0]
  have h1 : t*u^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hx).le (sq_nonneg u)]
  have h2 : u^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg u)]
  have h3 : s*u ≤ t := by
    have ht4 : (s*u)^2 ≤ t^2 := by
      rw [mul_pow,← ht3]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
    nlinarith
  have h4 : c ≤ 152*D+16*t := by nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
  have h5 : r*c ≤ A*(152*D+16*t) := by
    exact (mul_le_mul_of_nonneg_left h4 hr).trans
      (mul_le_mul_of_nonneg_right hra (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hD ha.le,mul_pos ha ht0]

theorem variable_cost {s D h g e b u f : ℝ} (hs : 0 ≤ s) (hD : 1 ≤ D)
    (he : 0 < e) (hu : g ≤ 2*e*u) (hf : f ≤ 4*h)
    (hh : h=e*u^2) (hb : b ≤ 16*e+4*(2*s*g+D*(2*e+8*f))) :
    b/e ≤ 24*D+16*s*u+128*D*u^2 := by
  have hd : 0 ≤ D := by linarith
  rw [div_le_iff₀ he]
  rw [hh] at hf
  linarith [mul_le_mul_of_nonneg_left hu hs,
     mul_le_mul_of_nonneg_left hf hd, mul_le_mul_of_nonneg_right hD he.le]

theorem one_grid_upper {n s rho x v : ℝ}
    (hn : 2 ≤ n) (hs : 0 ≤ s) (hr : 0 ≤ rho)
    (h : v ≤ s*rho*n/(n-1)*(x*(1-x))) : v ≤ s*rho/2 := by
  have h1 : n/(n-1) ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < n-1)]; linarith
  have h2 : 0 ≤ n/(n-1) := div_nonneg (by linarith) (by linarith)
  rw [mul_div_assoc] at h
  have h3 := mul_le_mul_of_nonneg_left (show x*(1-x) ≤ 1/4 by nlinarith [sq_nonneg (x-1/2)])
    (show 0 ≤ s*rho*(n/(n-1)) by positivity)
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hr)]

end Dropout

#print axioms Dropout.block_master
#print axioms Dropout.child_choice
#print axioms Dropout.half_ratio
#print axioms Dropout.sampling_sandwich
#print axioms Dropout.reciprocal_mix
#print axioms Dropout.profile_cost
#print axioms Dropout.fixed_profile_floor
#print axioms Dropout.variable_profile_floor
#print axioms Dropout.variable_cost
#print axioms Dropout.one_grid_upper
