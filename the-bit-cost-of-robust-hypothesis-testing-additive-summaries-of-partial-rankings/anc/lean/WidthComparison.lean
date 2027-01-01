import WidthSwitch
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {J Ω A B : Type} [Fintype J] [Nonempty J] [Fintype Ω] [Fintype A] [Fintype B]
variable {X Y : Ω → J → ℝ}

def mix (X Y : Ω → J → ℝ) (d β t : ℝ) (x : Ω) (j : J) :=
  β*(Real.cos t * X x j + d * Real.sin t * Y x j)

def pressure (X Y : Ω → J → ℝ) (d β t : ℝ) :=
  ∑ x, Real.log (part (mix X Y d β t x))

theorem pressure_deriv (X Y : Ω → J → ℝ) (d β t : ℝ) :
    HasDerivAt (pressure X Y d β)
      (β*(d*Real.cos t * score (mix X Y d β t) Y - Real.sin t * score (mix X Y d β t) X)) t := by
  let u := mix X Y d β
  let v := fun x j => β*(-Real.sin t * X x j + d * Real.cos t * Y x j)
  have hh (x : Ω) : HasDerivAt (fun s => Real.log (part (u s x)))
      ((∑ j, Real.exp (u t x j) * v x j) / part (u t x)) t := by
    apply HasDerivAt.log _ (part_pos _).ne'
    apply HasDerivAt.fun_sum (A := fun j s => Real.exp (u s x j))
    intro j _
    apply HasDerivAt.exp
    exact (((Real.hasDerivAt_cos t).mul_const (X x j)).add
      (((Real.hasDerivAt_sin t).const_mul d).mul_const (Y x j))).const_mul β
  have hh' := HasDerivAt.fun_sum (u := univ) (A := fun x s => Real.log (part (u s x)))
    (fun x _ => hh x)
  convert hh' using 1
  all_goals try rfl
  simp only [score,mul_sum,mul_sub,← sum_sub_distrib,sum_div]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro j _
  unfold v prob u
  ring

structure Coupling (X Y : Ω → J → ℝ) (A B : Type) [Fintype A] [Fintype B] (N : ℝ) where
  mx : Moves X A 2
  my : Moves Y B (2*N)
  fixedX : ∀ x b, X (my.step b x) = X x
  fixedY : ∀ x a, Y (mx.step a x) = Y x
  boundX : ∀ x a i, |mx.jump x a i| ≤ 2
  boundY : ∀ x b i, |my.jump x b i| ≤ 4
  dominates : ∀ x i j, N * mx.dist2 x i j ≤ my.dist2 x i j

variable {N : ℝ}

theorem power_le (C : Coupling X Y A B N) (U : Ω → J → ℝ) :
    N * C.mx.power U ≤ C.my.power U := by
  rw [power_metric,power_metric]
  simp only [mul_sum]
  apply sum_le_sum;intro x _
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (C.dominates _ _ _) (mul_pos (prob_pos _ _) (prob_pos _ _)).le

theorem deriv_nonneg (C : Coupling X Y A B N) (hn : 0 < N) {d β L t : ℝ}
    (hd : Real.exp (2*L) = d) (h1 : 1 ≤ d) (hb : 0 < β) (hL : 4*d*β ≤ L)
    (ht : t ∈ Set.Icc 0 (Real.pi/2)) :
    0 ≤ d*Real.cos t*score (mix X Y d β t) Y - Real.sin t * score (mix X Y d β t) X := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
  have hd0 : 0 < d := by linarith
  let U := mix X Y d β t
  have hx (x a i) : U x i - U (C.mx.step a x) i = β*Real.cos t * C.mx.jump x a i := by
    unfold U mix Moves.jump
    rw [C.fixedY]; ring
  have hy (x b i) : U x i - U (C.my.step b x) i = β*d*Real.sin t * C.my.jump x b i := by
    unfold U mix Moves.jump
    rw [C.fixedX]; ring
  have hX := (switch_bounds C.mx U (L := L) (by positivity) hx (by
    intro x a i
    rw [hx,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β*Real.cos t)]
    have h := mul_le_mul (Real.cos_le_one t) (C.boundX x a i) (abs_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_right h1 hb.le,hL,hb])).2
  have hY := (switch_bounds C.my U (L := L) (by positivity) hy (by
    intro x b i
    rw [hy,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β*d*Real.sin t)]
    have h := mul_le_mul (Real.sin_le_one t) (C.boundY x b i) (abs_nonneg _) zero_le_one
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hb hd0).le,hL])).1
  rw [hd] at hX hY
  have h3 : β*Real.sin t*C.my.power U ≤ 4*(2*N)*score U Y :=
    le_of_mul_le_mul_left (by linarith only [hY]) hd0
  apply le_of_mul_le_mul_left _ (show 0 < 8*N by positivity)
  change _ ≤ 8*N*(d*Real.cos t*score U Y - Real.sin t*score U X)
  linarith only [mul_le_mul_of_nonneg_left hX (mul_nonneg hn.le hs : 0 ≤ N*Real.sin t),
    mul_le_mul_of_nonneg_left (power_le C U) (show 0 ≤ d*β*Real.cos t*Real.sin t by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ d*Real.cos t by positivity)]


theorem compare (C : Coupling X Y A B N) (hn : 0 < N) {d β L : ℝ}
    (hd : Real.exp (2*L) = d) (h1 : 1 ≤ d) (hb : 0 < β) (hL : 4*d*β ≤ L)
    (Z W : Ω → ℝ) (hx : ∀ x, ∃ i, Z x ≤ X x i) (hy : ∀ x i, Y x i ≤ W x) :
    β * (∑ x, Z x) ≤ (Fintype.card Ω:ℝ) * Real.log (Fintype.card J) +
      β * d * (∑ x, W x) := by
  have hm : MonotoneOn (pressure X Y d β) (Set.Icc 0 (Real.pi/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (pressure_deriv X Y d β t).continuousAt.continuousWithinAt)
      (fun t _ => (pressure_deriv X Y d β t).hasDerivWithinAt)
    intro t ht
    exact mul_nonneg hb.le (deriv_nonneg C hn hd h1 hb hL (interior_subset ht))
  have hp := Real.pi_div_two_pos.le
  apply le_trans _ ((hm (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp).trans _)
  · rw [mul_sum]
    apply sum_le_sum
    intro x _
    obtain ⟨i,hi⟩ := hx x
    have he := single_le_sum (f := fun j => Real.exp (mix X Y d β 0 x j))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
    have h := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at h
    apply (mul_le_mul_of_nonneg_left hi hb.le).trans
    simpa only [mix,Real.cos_zero,Real.sin_zero,one_mul,mul_zero,zero_mul,add_zero,part] using h
  · rw [← card_univ (α := Ω),← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have he : part (mix X Y d β (Real.pi/2) x) ≤ Fintype.card J * Real.exp (β*d*W x) := by
      rw [← card_univ (α := J),← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i _
      simp only [mix,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,mul_one,zero_add,
        Real.exp_le_exp,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hy x i) (mul_nonneg hb.le (by linarith))
    have h := Real.log_le_log (part_pos _) he
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h

#print axioms compare

end Wd
end Certificate