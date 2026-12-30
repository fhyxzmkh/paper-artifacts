import Channel
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

theorem dot_neg (x y : Row T) : dot x (neg y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

theorem dot_symm (x y : Row T) : dot x y = dot y x := by simp [dot,mul_comm]

theorem dot_self (x : Row T) : dot x x = T := by
  have e (i : Fin T) : sign (x i)*sign (x i)=1 := by cases x i <;> norm_num [sign]
  simp [dot,e]

theorem dot2_sum (x : Row T) (w : Row T → ℝ)
    (iso : ∀ j k, ∑ y, w y * (sign (y j)*sign (y k)) = if j=k then 1 else 0) :
    ∑ y, w y * dot x y ^ 2 = T := by
  simp only [dot, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  suffices h : ∀ j, (∑ y, ∑ k, w y * (sign (x j) * sign (y j) *
      (sign (x k)*sign (y k)))) = sign (x j)*sign (x j) by
    simp_rw [h]
    exact dot_self x
  intro j
  rw [Finset.sum_comm]
  have e (k : Fin T) : (∑ y, w y * (sign (x j)*sign (y j)*(sign (x k)*sign (y k)))) =
      sign (x j)*sign (x k)*(if j=k then 1 else 0) := by
    rw [← iso, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [e,mul_ite]

theorem dot2_fair (x : Row T) :
    ∑ y, dot x y ^ 2 = (T:ℝ)*Fintype.card (Row T) := by
  have hc := cardPos T
  have e (j k : Fin T) :
      (∑ y : Row T, (1/(Fintype.card (Row T):ℝ)) * (sign (y j)*sign (y k))) =
        if j=k then 1 else 0 := by
    rw [← Finset.mul_sum, sign2]
    split <;> simp
  have g := dot2_sum x _ e
  rw [← Finset.mul_sum, one_div, inv_mul_eq_div, div_eq_iff hc.ne'] at g
  exact g

def fourth (Q : Channel T) :=
  ∑ x, uniformAverage Q x * (∑ y, uniformAverage Q y * dot x y ^ 4)

theorem fairEven (f : Row T → ℝ) (hf : ∀ y, f (neg y) = f y) :
    (∑ y, uniformAverage (channel F p ht) y * f y) =
    49 / (100*T) * (∑ i, (f (F.u i) + f (F.v i))) +
    (∑ y, f y) / (50 * Fintype.card (Row T)) := by
  let x : Row T := fun _ => true
  have e (y : Row T) : uniformAverage (channel F p ht) y = wt F 0 x y := by
    rw [average]; simp [wt]
  simp_rw [e]
  simpa using even_formula F 0 x f hf

theorem avgpos (x : Row T) : 0 ≤ uniformAverage (channel F p ht) x := by
  rw [average]
  exact wt_pos F ht _ _ (by norm_num)

theorem avgmass : ∑ y, uniformAverage (channel F p ht) y = 1 := by
  unfold uniformAverage
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [Channel.mass]

theorem fourthUpper : fourth (channel F p ht) ≤ (T:ℝ)^3 := by
  let w := uniformAverage (channel F p ht)
  have h (x : Row T) : (∑ y, w y * dot x y ^ 4) ≤ (T:ℝ)^3 := by
    have g := dot2_sum x w (isotropic F p ht)
    calc
      _ ≤ ∑ y, (T:ℝ)^2 * (w y * dot x y ^ 2) := by
        apply Finset.sum_le_sum
        intro y _
        have d : dot x y ^ 2 ≤ (T:ℝ)^2 := by
          simpa using pow_le_pow_left₀ (abs_nonneg _) (dot_le x y) 2
        have m : 0 ≤ w y * dot x y ^ 2 := mul_nonneg (avgpos F p ht y) (sq_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_right d m]
      _ = _ := by rw [← Finset.mul_sum,g]; ring
  exact (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (avgpos F p ht x)).trans_eq (by
      rw [← Finset.sum_mul, avgmass, one_mul])

theorem fourthLower :
    (49/50:ℝ)^2 * T^3 / 2 ≤ fourth (channel F p ht) := by
  let f (x : Row T) := ∑ y, uniformAverage (channel F p ht) y * dot x y ^ 4
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have e (x : Row T) : f (neg x) = f x := by
    have d (y : Row T) : dot (neg x) y = -dot x y := by simp [dot, Finset.sum_neg_distrib]
    simp only [f,d,show ∀ r : ℝ, (-r)^4 = r^4 from fun r => by ring]
  have nn (x : Row T) : 0 ≤ f x :=
    Finset.sum_nonneg fun y _ => mul_nonneg (avgpos F p ht y) (by positivity)
  have key (x : Row T) (i : Fin T) (hx : x=F.u i ∨ x=F.v i) :
      49/(100*(T:ℝ)) * T^4 ≤ f x := by
    unfold f
    rw [fairEven F p ht (fun y => dot x y ^ 4) (by intro y; rw [dot_neg]; ring)]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => dot x (F.u j)^4 + dot x (F.v j)^4) (fun j _ => by positivity)
      (Finset.mem_univ i))
    rcases hx with rfl|rfl
    · rw [dot_self]; exact le_add_of_nonneg_right (by positivity)
    · rw [dot_self]; exact le_add_of_nonneg_left (by positivity)
  change _ ≤ ∑ x, uniformAverage (channel F p ht) x * f x
  rw [fairEven F p ht f e]
  refine le_add_of_le_of_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun x _ => nn x) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
    fun i _ => add_le_add (key _ i (Or.inl rfl)) (key _ i (Or.inr rfl))) (by positivity))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

#print axioms fourthLower
#print axioms fourthUpper
end Sprint

