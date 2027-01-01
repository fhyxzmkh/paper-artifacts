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

/-- For either half, parent coordinates have mean ±1/4 + z_child/2. -/
theorem half_energy (c z q : ℝ) (hc : c^2 = 1/16) (hq : (c+z/2)^2 ≤ q) :
    1 ≤ 32*q + 8*z^2 := by
  nlinarith [sq_nonneg (c+z)]

theorem child_energy (p l r q L R : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 1 ≤ 32*l + 8*L) (hr : 1 ≤ 32*r + 8*R)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hq : q=p*l+(1-p)*r) :
    1 ≤ 32*q + 8*(L+R) := by
  nlinarith [mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hr
    (sub_nonneg.mpr hp'), mul_nonneg hp hR, mul_nonneg (sub_nonneg.mpr hp') hL]

/-- r is the missing fraction among the invited points in the window.
    m=0 is handled by child energy. Real division at zero is zero. -/
theorem parent_charge (k m r q H : ℝ)
    (hk : 0 < k) (hm : 0 ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 0 ≤ q) (hh : 0 ≤ H) (hz : m=0 → q=0)
    (he : 1 ≤ 32*q + 8*H) :
    r ≤ r*m/(4*k) + 64*k*(r*q/m) + 16*H := by
  by_cases ht : 1 ≤ 16*H
  · have hn : 0 ≤ r*m/(4*k) + 64*k*(r*q/m) := by positivity
    linarith
  have hu : 1 ≤ 64*q := by linarith
  have hm' : 0 < m := lt_of_le_of_ne hm (fun h => by linarith [hz h.symm])
  have hbase : 1 ≤ m/(4*k) + 64*k*q/m := by
    field_simp
    nlinarith [sq_nonneg (m-2*k),mul_le_mul_of_nonneg_left hu (sq_nonneg k)]
  have h := mul_le_mul_of_nonneg_left hbase hr
  simp only [div_eq_mul_inv] at h ⊢
  linarith

/-- The first and second inclusion probabilities, for a simple random
    sample of size m from l. No positive lower bound on m/l. -/
theorem moment_charge (l m q z2 A B p u : ℝ)
    (hl : 0 < l) (hm : 0 < m) (hm' : m ≤ l)
    (ha : 0 ≤ A) (hu : 0 ≤ u)
    (h1 : p*l=m) (h2 : u*(l-1)=p*(m-1))
    (hq : m*q=p*A)
    (hz : m^2*z2=p*A+u*(B^2-A)) (hl1 : l=1 → u=0) (hl2 : 1 ≤ l) :
    (1-m/l)*q/m ≤ z2 := by
  have hp : 0 ≤ p := by nlinarith
  have hle : l*u ≤ p*m := by
    rcases hl2.eq_or_lt with h|h
    · rw [hl1 h.symm,mul_zero]; positivity
    have hsmall : u ≤ p := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    linarith
  have h3 : l*(p*A+u*(B^2-A)) ≥ (l-m)*(p*A) := by
    nlinarith [mul_le_mul_of_nonneg_right hle ha,
      mul_nonneg (mul_nonneg hl.le hu) (sq_nonneg B)]
  field_simp
  rw [← hz,← hq] at h3
  nlinarith

theorem roster_weight (a l m m2 : ℝ) (hl : 0 < l) (he : m=a*l) (hv : m^2 ≤ m2) :
    1-m/l = 1-a ∧ m-m2/l ≤ (1-a)*m := by
  constructor
  · rw [he]; field_simp
  · rw [sub_le_comm,sub_mul,one_mul,sub_sub_cancel,le_div_iff₀ hl]
    exact le_trans (le_of_eq (by rw [he]; ring)) hv

/-- Inputs are averaged quantities. G and P denote the parent and
    previous-scale energies including the half-credit on empty windows. -/
theorem scale_pair (k rho rm rq H G P : ℝ)
    (hk : 8 ≤ k) (hP : 0 ≤ P)
    (hc : rho ≤ rm/(4*k)+64*k*rq+16*H)
    (hw : rm ≤ 2*rho*k) (hm : k*rq ≤ G) (hh : k*H=4*P) :
    rho ≤ 128*G+16*P := by
  have hx : rm/(4*k) ≤ rho/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 4*k)]
    linarith
  have hy : H ≤ P/2 := by nlinarith
  linarith

theorem average_energy (G : ℕ → ℝ) (rho : ℝ) (J : ℕ)
    (hp : ∀ j, 0 ≤ G j) (hr : 0 ≤ rho) (hj : 2 ≤ J)
    (hb : ∀ i ∈ range (J-1), rho ≤ 128*G (i+1)+16*G i) :
    rho/288 ≤ (∑ i ∈ range J, G i)/J := by
  have h := sum_le_sum hb
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hs := sum_range_succ' G (J-1)
  have ht := sum_range_succ G (J-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at hs ht
  rw [Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one] at h
  have hd : (2:ℝ) ≤ J := by exact_mod_cast hj
  rw [le_div_iff₀ (by linarith : (0:ℝ)<J)]
  nlinarith [hp 0,hp (J-1),mul_le_mul_of_nonneg_right hd hr]


/-- Expansion of the second moment from joint inclusion probabilities. -/
theorem sample_square {ι Ω : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset Ω)
    (w : Ω → ℝ) (b : ι → Ω → ℝ) (x : ι → ℝ) (p u : ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, w a*(b i a*b j a)) =
        u + (if j=i then p-u else 0)) :
    (∑ a ∈ A, w a * (∑ i ∈ I, b i a*x i)^2) =
    p*(∑ i ∈ I, (x i)^2)+u*((∑ i ∈ I, x i)^2 - ∑ i ∈ I, (x i)^2) := by
  have h1 (a : Ω) : w a * (∑ i ∈ I, b i a*x i)^2 =
      ∑ i ∈ I, ∑ j ∈ I, (w a*(b i a*b j a))*(x i*x j) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h2 (i : ι) (hi : i ∈ I) :
      (∑ a ∈ A, ∑ j ∈ I, (w a*(b i a*b j a))*(x i*x j)) =
        (u*x i)*(∑ j ∈ I, x j)+(p-u)*(x i)^2 := by
    rw [sum_comm]
    have aux (j : ι) (hj : j ∈ I) :
        (∑ a ∈ A, (w a*(b i a*b j a))*(x i*x j)) =
        u*x i*x j + (if j=i then (p-u)*(x i)^2 else 0) := by
      rw [← sum_mul,h i hi j hj]
      by_cases he : j=i
      · subst j; simp; ring
      · simp [he]; ring
    rw [sum_congr rfl aux,sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left hi]
  rw [sum_congr rfl (fun a _ => h1 a),sum_comm,sum_congr rfl h2,
    sum_add_distrib,← sum_mul,← mul_sum,← mul_sum]
  ring

/-- An equivalent identity for including one point then a distinct point. -/
theorem inclusion_relation {ι Ω : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset Ω)
    (w : Ω → ℝ) (b : ι → Ω → ℝ) (m p u : ℝ)
    (hn : I.Nonempty)
    (hc : ∀ a ∈ A, ∑ j ∈ I, b j a = m)
    (h1 : ∀ i ∈ I, ∑ a ∈ A, w a*b i a = p)
    (h2 : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, w a*(b i a*b j a)) =
      u+(if j=i then p-u else 0)) :
    u*((I.card:ℝ)-1) = p*(m-1) := by
  obtain ⟨i,hi⟩ := hn
  have h := sum_congr (s₁:=I) rfl (h2 i hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left hi,sum_comm] at h
  simp only [← mul_sum] at h
  have he (a) (ha : a ∈ A) : w a*(b i a*(∑ j ∈ I, b j a)) = w a*b i a*m := by
    rw [hc a ha,mul_assoc]
  rw [sum_congr rfl he,← sum_mul,h1 i hi] at h
  linarith

end Dropout

#print axioms Dropout.half_energy
#print axioms Dropout.child_energy
#print axioms Dropout.parent_charge
#print axioms Dropout.moment_charge
#print axioms Dropout.roster_weight
#print axioms Dropout.scale_pair
#print axioms Dropout.average_energy
#print axioms Dropout.sample_square
#print axioms Dropout.inclusion_relation
