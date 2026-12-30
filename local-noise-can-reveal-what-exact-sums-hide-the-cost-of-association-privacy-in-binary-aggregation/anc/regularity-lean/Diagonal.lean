import Bilinear
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T) (j : Fin T)

lemma A_pow (z : Row T) : A F j z z = power (F.u j) z - power (F.v j) z := by
  simp only [A,pr_dot,div_mul_div_comm,power,sq]

include ht in
lemma A_uniform : ∑ z, A F j z z ^ 2 ≤ 2 * Fintype.card (Row T) / (T:ℝ) := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have g (u z : Row T) : power u z ≤ 1 := by
    unfold power
    rw [div_le_iff₀ (by positivity : 0 < (T:ℝ)^2),one_mul]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (dot_le u z) 2
  have e (u : Row T) : (∑ z, power u z) = (Fintype.card (Row T):ℝ)/T := by
    unfold power
    rw [← Finset.sum_div,dot2_fair]
    field_simp
  have m (z : Row T) : A F j z z ^ 2 ≤ power (F.u j) z + power (F.v j) z := by
    rw [A_pow]
    have nn (u : Row T) : 0 ≤ power u z := by unfold power; positivity
    nlinarith [nn (F.u j),nn (F.v j),g (F.u j) z,g (F.v j) z]
  exact (Finset.sum_le_sum (s:=Finset.univ) fun z _ => m z).trans_eq (by
    rw [Finset.sum_add_distrib,e,e];ring)

theorem A_single (x : Row T) :
    ∑ z, (channel F p ht).weight x z * A F j z z ^ 2 ≤ 10298/10000/T := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have hc := cardPos T
  have he (z : Row T) : A F j (neg z) (neg z)^2 = A F j z z^2 := by
    simp only [A_pow,power,dot_neg,neg_sq]
  change (∑ z, wt F p.a x z * A F j z z ^ 2) ≤ _
  rw [even_formula F p.a x (fun z => A F j z z ^ 2) he]
  let d (i : Fin T) : ℝ := (if i=j then 1 else 0)-1/(T:ℝ)
  have dsum : ∑ i, d i ^ 2 ≤ 1 := by
    have e (i : Fin T) : d i ^ 2 =
        (if i=j then 1-2/(T:ℝ) else 0)+(1/(T:ℝ))^2 := by
      unfold d;split_ifs <;> ring
    simp only [e,Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    linarith
  have g (i : Fin T) :
      (1+p.a*delta F x i 1) * A F j (F.u i) (F.u i)^2 +
      (1+p.a*delta F x i (-1)) * A F j (F.v i) (F.v i)^2 ≤ 202/100 * d i ^ 2 := by
    have a : A F j (F.u i) (F.u i) = d i := by
      rw [A_pow,selfPower F.hu ht,(crossPower F j i).2]
    have b : A F j (F.v i) (F.v i) = -d i := by
      rw [A_pow,selfPower F.hv ht,(crossPower F j i).1];unfold d;ring
    have t : |F.tau i| = 1 := by nlinarith [sq_abs (F.tau i),F.unit i,abs_nonneg (F.tau i)]
    have l : F.tau i * avg x ≤ 1 := (le_abs_self _).trans (by rw [abs_mul,t,one_mul];exact avg_le ht x)
    rw [a,b,neg_sq,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold delta
    nlinarith only [mul_le_mul_of_nonneg_left l p.pos.le,p.small]
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => g i
  rw [← Finset.mul_sum] at b
  have b' := b.trans (mul_le_mul_of_nonneg_left dsum (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ 49/(100*(T:ℝ))))
    (div_le_div_of_nonneg_right (A_uniform F ht j) (by positivity))).trans_eq ?_
  field_simp
  ring

#print axioms A_single
end Sprint
