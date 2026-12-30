import Overlap
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ}

def flipAt (i : Fin T) (y : Row T) : Row T := Function.update y i (!(y i))
lemma invol (i : Fin T) : Function.Involutive (flipAt i) := by
  intro y; simp [flipAt]

lemma fourth_fair (x : Row T) :
    ∑ y, dot x y ^ 4 = (3*(T:ℝ)^2-2*T)*Fintype.card (Row T) := by
  let r (i : Fin T) (y : Row T) := sign (x i)*sign (y i)
  have e (i : Fin T) (y : Row T) : dot x (flipAt i y) = dot x y - 2*r i y := by
    have g (l : Fin T) : sign (x l) * sign (flipAt i y l) =
        sign (x l)*sign (y l) - (if i=l then 2*r i y else 0) := by
      by_cases hi : i=l
      · subst l; simp [flipAt,r];cases x i <;> cases y i <;> norm_num [sign]
      · simp [flipAt,hi,Ne.symm hi]
    simp only [dot,g,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  have pair (i : Fin T) (y : Row T) :
      r i y * dot x y ^ 3 + r i (flipAt i y) * dot x (flipAt i y) ^ 3 =
        6 * dot x y ^ 2 - 12 * r i y * dot x y + 8 := by
    rw [e]
    simp only [r,flipAt,Function.update_self]
    cases x i <;> cases y i <;> norm_num [sign] <;> ring
  have one (i : Fin T) :
      ∑ y, (r i y * dot x y ^ 3 + r i (flipAt i y) * dot x (flipAt i y) ^ 3) =
      2 * ∑ y, r i y * dot x y ^ 3 := by
    have v := Equiv.sum_comp ((invol i).toPerm (flipAt i))
      (fun y => r i y * dot x y ^ 3)
    rw [Finset.sum_add_distrib,two_mul]
    exact congrArg (fun t => (∑ y, r i y * dot x y ^ 3)+t) v
  have two := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => one i
  simp_rw [pair] at two
  rw [Finset.sum_comm,← Finset.mul_sum,Finset.sum_comm (f:=fun i y => r i y * dot x y ^ 3)] at two
  have rs (y : Row T) : (∑ i, r i y) = dot x y := rfl
  have q (y : Row T) : dot x y * dot x y ^ 3 = dot x y ^ 4 := by ring
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rs,q,show ∀ a : ℝ, 12*a*a=12*a^2 from fun a => by ring,dot2_fair] at two
  linarith only [two]

theorem regular_fourth (Q : Channel T) :
    fourth Q ≤ (3*(T:ℝ)^2-2*T) * densityL2 Q ^ 2 := by
  let w := uniformAverage Q
  let c := (Fintype.card (Row T) : ℝ)
  let r := 3*(T:ℝ)^2-2*T
  have h (x y : Row T) : w x * (w y * dot x y ^ 4) ≤
      (w x ^ 2 * dot x y ^ 4 + w y ^ 2 * dot y x ^ 4)/2 := by
    rw [dot_symm y x]
    nlinarith only [mul_nonneg (sq_nonneg (w x-w y)) (show 0 ≤ dot x y ^ 4 by positivity)]
  have g : ∑ x, ∑ y, w x * (w y * dot x y ^ 4) ≤
      ∑ x, ∑ y, (w x ^ 2 * dot x y ^ 4 + w y ^ 2 * dot y x ^ 4)/2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
  have sw : (∑ x, ∑ y, w y ^ 2 * dot y x ^ 4) = ∑ x, ∑ y, w x ^ 2 * dot x y ^ 4 :=
    Finset.sum_comm
  simp only [← Finset.sum_div,Finset.sum_add_distrib,sw] at g
  have a : (∑ x, ∑ y, w x ^ 2 * dot x y ^ 4) = (∑ x, w x ^ 2) * (r*c) := by
    simp only [← Finset.mul_sum,fourth_fair,← Finset.sum_mul,r,c]
  rw [a] at g
  simp only [← Finset.mul_sum] at g
  apply g.trans_eq
  rw [densityL2,Real.sq_sqrt (by positivity)]
  simp only [uniformOutputDensity,mul_pow,← Finset.mul_sum]
  unfold r c w
  have hc := cardPos T
  field_simp
  ring

#print axioms regular_fourth
end Sprint
