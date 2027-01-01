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

/-- Uniform sampling over the adjacent experiment. For a cell with
    b occupied ranks the transported mass is b/m, by rank_average. -/
theorem adjacent_atom {k z b m weight : ℝ}
    (hk : 0 ≤ k) (hb : 1 ≤ b) (hm : 0 < m)
    (hw : 0 ≤ weight) (hw' : weight ≤ 1) :
    |2*z*k*(b+1)/(m+1)*weight| ≤ 4*(k*|z|) *(b/m) := by
  have hs : 0 < m+1 := by linarith
  rw [abs_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg hk,abs_of_nonneg (by linarith : 0 ≤ b+1),
    abs_of_pos hs,abs_of_nonneg hw]
  have hpos : 0 < b+1 := by linarith
  refine (mul_le_of_le_one_right (by positivity) hw').trans ?_
  have hz := abs_nonneg z
  have h : (b+1)*m ≤ 2*b*(m+1) := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hk hz)]

theorem adjacent_first (I : Finset ℕ) (omega : ℕ → ℝ) (k z b m : ℝ)
    (hk : 0 ≤ k) (hb : 0 < b) (hm : 0 < m)
    (hw : ∀ r ∈ I, 0 ≤ omega r)
    (hs : (∑ r ∈ I, omega r)/(m+1)=b/m) :
    (∑ r ∈ I, |2*z*k*(b+1)/(m+1)*omega r|)/(b+1) = 2*(k*|z|) *(b/m) := by
  have h (r) (hr : r ∈ I) : |2*z*k*(b+1)/(m+1)*omega r| =
      (2*|z| *(k*(b+1))/(m+1))*omega r := by
    rw [abs_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg hk,abs_of_pos (by positivity : 0 < b+1),
      abs_of_pos (by positivity : 0 < m+1),abs_of_nonneg (hw r hr)]
    ring
  rw [sum_congr rfl h,← mul_sum,← hs]
  field_simp

/-- A block with three equiprobable common values 0, 1/2, 1 (translated)
    and only two distinct responses. -/
theorem three_levels (a b c : ℝ) (h : a=b ∨ b=c) :
    1/24 ≤ (a^2+(b-1/2)^2+(c-1)^2)/3 := by
  rcases h with h|h
  · subst a; nlinarith [sq_nonneg (b-1/4),sq_nonneg (c-1)]
  · subst c; nlinarith [sq_nonneg (b-3/4),sq_nonneg a]

/-- Baseline for a uniformly chosen unit cell: E m ≤ 1. -/
theorem baseline_cost (r p m : ℝ) (h1 : m ≤ 1) (h2 : 2*(1-p) ≤ m)
    (h3 : p/24 ≤ r) : 1/48 ≤ r := by linarith

/-- All three quantities are in scaled units. b is E[H²],
    where H is collapsed over the adjacent branch only. -/
theorem exact_energy {J a V b : ℝ} (hj : 0 < J) (ha : J ≤ a) (hv : 0 ≤ V)
    (h : b ≤ 16*V/a + (8*(104/5)*(J*V))/(2*J^2)) :
    b*J ≤ 100*V := by
  have he : 16*V/a ≤ 16*V/J := div_le_div_of_nonneg_left (by positivity) hj ha
  have hx : 8*(104/5)*(J*V)/(2*J^2) = (416/5)*V/J := by field_simp; ring
  rw [hx] at h
  have hu : b ≤ 100*V/J := by
    have h1 := div_nonneg hv hj.le
    simp only [div_eq_mul_inv] at h he h1 ⊢
    linarith
  exact (le_div_iff₀ hj).mp hu

theorem logarithmic_cost {J a V b R rho corr target : ℝ}
    (hj : 0 < J) (ha : J ≤ a) (ha' : 8 ≤ a) (hr : 1/48 ≤ R)
    (hp : 0 < rho) (hv : rho/288 ≤ V)
    (he : b ≤ 16*V/a + (8*(104/5)*(J*V))/(2*J^2))
    (ht : (V-target)^2 ≤ V/(2*J*a))
    (hc : corr^2 ≤ R*b) (hcanc : target+corr=0) :
    rho*J/41472 ≤ R := by
  have hv' : 0 < V := by linarith
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < R := by linarith
  have he' := exact_energy hj ha hv'.le he
  have h1 : J*(V-target)^2 ≤ 3*R*V := by
    rw [le_div_iff₀ (by positivity : 0 < 2*J*a)] at ht
    have hx := mul_le_mul_of_nonneg_left ha' (show 0 ≤ J*(V-target)^2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hr hv'.le]
  have h2 : J*corr^2 ≤ 100*R*V := by
    nlinarith [mul_le_mul_of_nonneg_left hc hj.le,mul_le_mul_of_nonneg_left he' hr0.le]
  have h3 : V^2 ≤ 6*(V-target)^2 + 6/5*corr^2 := by
    rw [show corr = -target by linarith]
    nlinarith [sq_nonneg (5*(V-target)-target)]
  have h4 : J*V ≤ 144*R := by
    apply le_of_mul_le_mul_right _ hv'
    nlinarith [mul_le_mul_of_nonneg_left h3 hj.le]
  nlinarith [mul_le_mul_of_nonneg_left hv hj.le]

theorem rough_energy {J a V b : ℝ} (hj : 0 < J) (ha : J ≤ a) (hv : 0 ≤ V)
    (h : b ≤ 16*V/a + (1024*(104/5)*(J*V))/(4*J^2)) :
    b*J ≤ 5400*V := by
  have he : 16*V/a ≤ 16*V/J := div_le_div_of_nonneg_left (by positivity) hj ha
  have hx : 1024*(104/5)*(J*V)/(4*J^2) = (133120/25)*V/J := by field_simp; ring
  rw [hx] at h
  have hu : b ≤ 5400*V/J := by
    have h1 := div_nonneg hv hj.le
    simp only [div_eq_mul_inv] at h he h1 ⊢
    linarith
  exact (le_div_iff₀ hj).mp hu

/-- A depth linear in R/v suffices. The collapsed P coefficient is
    averaged before taking the square, the endpoint terms are disjoint. -/
theorem linear_depth {J a V b R rho v gain eps loss err proj : ℝ}
    (hj : 0 < J) (ha : J ≤ a) (hr : 0 ≤ R)
    (hv : 0 < v) (hV : v ≤ V) (hrho : rho/288 ≤ V)
    (hbase : 1024 ≤ a*v)
    (hdepth : 86400*R ≤ J*v)
    (he : b ≤ 16*V/a + (1024*(104/5)*(J*V))/(4*J^2))
    (hl : loss^2 ≤ 16*V/a)
    (hc : err^2 ≤ R*b)
    (hp : 64*proj^2 ≤ v^2)
    (hs : V-loss+err-proj-eps ≤ gain) :
    rho/576 ≤ gain+eps := by
  have hv' := hv.trans_le hV
  have h0 := hj.trans_le ha
  have hb := rough_energy hj ha hv'.le he
  have hl' : 64*loss^2 ≤ V^2 := by
    rw [le_div_iff₀ h0] at hl
    apply le_of_mul_le_mul_right _ h0
    linarith [mul_le_mul_of_nonneg_right
      (hbase.trans (mul_le_mul_of_nonneg_left hV h0.le)) hv'.le]
  have he' : 16*err^2 ≤ V^2 := by
    apply le_of_mul_le_mul_right _ hj
    linarith [mul_le_mul_of_nonneg_right hc hj.le,
      mul_le_mul_of_nonneg_left hb hr,
      mul_le_mul_of_nonneg_right (hdepth.trans
        (mul_le_mul_of_nonneg_left hV hj.le)) hv'.le]
  have he1 : -V/4 ≤ err := by nlinarith
  have hl1 : loss ≤ V/8 := by nlinarith
  have hp1 : proj ≤ v/8 := by nlinarith
  linarith

theorem fixed_step {K v Y : ℝ} (hk : 2 ≤ K) (hy : Y ≤ 4*K^2) :
    64*(Y*(2*K^3*(v/(16*K^3))^2)) ≤ v^2 := by
  have h : 0 < K := by linarith
  have hh : Y ≤ 2*K^3 := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*K^3*(v/(16*K^3))^2))
    (by norm_num : (0:ℝ) ≤ 64)) ?_
  apply le_of_eq
  field_simp
  ring

end Dropout

#print axioms Dropout.adjacent_atom
#print axioms Dropout.adjacent_first
#print axioms Dropout.three_levels
#print axioms Dropout.baseline_cost
#print axioms Dropout.exact_energy
#print axioms Dropout.logarithmic_cost
#print axioms Dropout.rough_energy
#print axioms Dropout.linear_depth
#print axioms Dropout.fixed_step
