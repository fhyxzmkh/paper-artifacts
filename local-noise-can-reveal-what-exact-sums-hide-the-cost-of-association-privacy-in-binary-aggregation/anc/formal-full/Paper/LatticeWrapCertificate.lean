import Paper.Model

set_option autoImplicit false

namespace Paper

def centeredResidue (p x : ℤ) : ℤ := (x+p/2)%p-p/2

theorem centeredResidue_eq_of_mem {p x : ℤ}
    (hx : x ∈ Set.Ico (-(p/2)) (p-p/2)) :
    centeredResidue p x = x := by
  have h₀ : 0 ≤ x+p/2 := by linarith [hx.1]
  have h₁ : x+p/2 < p := by linarith [hx.2]
  rw [centeredResidue, Int.emod_eq_of_lt h₀ h₁,add_sub_cancel_right]

theorem finite_bounded_score_alias_error {α : Type*} [Fintype α] (p f g : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (bad : α → Prop) [DecidablePred bad]
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    (hEq : ∀ i, ¬bad i → f i = g i) :
    |(∑ i, p i*f i)-(∑ i, p i*g i)| ≤ ∑ i, if bad i then p i else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp i)]
  by_cases hi : bad i
  · rw [ite_eq_left hi]
    refine (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_,?_⟩) (hp i)).trans_eq (mul_one _)
    · linarith [(hf i).1,(hg i).2]
    · linarith [(hf i).2,(hg i).1]
  · rw [ite_eq_right hi,hEq i hi,sub_self,abs_zero,mul_zero]

theorem finite_exponential_abs_tail_bound {α : Type*} [Fintype α] (p X : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, if a ≤ |X i| then p i else 0) ≤
      Real.exp (-t*a) * ((∑ i, p i*Real.exp (t*X i)) + ∑ i, p i*Real.exp (-t*X i)) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [← mul_add]
  by_cases hi : a ≤ |X i|
  · rw [ite_eq_left hi,mul_left_comm]
    calc
      _ = p i*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ?_ (hp i)
    rcases le_total 0 (X i) with h | h
    · have h₀ : a ≤ X i := by simpa only [abs_of_nonneg h] using hi
      rw [mul_add,← Real.exp_add]
      have h₁ : 0 ≤ -t*a+t*X i := by nlinarith only [mul_le_mul_of_nonneg_left h₀ ht]
      exact (Real.one_le_exp_iff.mpr h₁).trans (le_add_of_nonneg_right (by positivity))
    · have h₀ : a ≤ -X i := by simpa only [abs_of_nonpos h] using hi
      rw [mul_add,← Real.exp_add (-(t)*a) (-(t)*X i)]
      have h₁ : 0 ≤ -t*a+-t*X i := by nlinarith only [mul_le_mul_of_nonneg_left h₀ ht]
      exact (Real.one_le_exp_iff.mpr h₁).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right hi]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp i) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

end Paper
