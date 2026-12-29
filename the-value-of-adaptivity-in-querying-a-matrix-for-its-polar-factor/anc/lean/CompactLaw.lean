import Empirical
open Real Filter Topology Finset MeasureTheory
namespace Polar
noncomputable section

def compactQ (s : ℝ) := 1/(1+s^2)
def tiltQ (a s : ℝ) := 1/(1+s^2+a)

lemma compactQ_range (s : ℝ) : compactQ s ∈ Set.Icc (0:ℝ) 1 := by
  unfold compactQ
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg s])⟩

lemma tilt_test {a : ℝ} (ha : 0 < a) : Test (tiltQ a) := by
  have hp : 0 < √(1+a) := by positivity
  have h := test_scale (1/√(1+a)) (axis_test hp)
  have e : (fun s => 1/√(1+a) * (√(1+a) / (√(1+a)^2+s^2))) = tiltQ a := by
    ext s
    rw [sq_sqrt (by positivity)]
    unfold tiltQ
    field_simp
    ring
  rw [e] at h
  exact h

lemma tilt_moment (k : ℕ) :
    Test (fun s => compactQ s ^ k) ∧
    ∀ a : ℝ, 0 < a → Test (fun s => compactQ s ^ k * tiltQ a s) := by
  induction k with
  | zero => simp only [pow_zero,one_mul]; exact ⟨test_const _,fun _ h => tilt_test h⟩
  | succ k ih =>
    have m : Test (fun s => compactQ s ^ (k+1)) := by
      refine test_approx (by unfold compactQ; fun_prop (disch:=intros; positivity)) ?_
      intro a ha
      refine ⟨_,ih.2 a ha,fun s _ => ?_⟩
      rw [pow_succ,← mul_sub,abs_mul]
      have hq := compactQ_range s
      have he : tiltQ a s - compactQ s = -(a*(compactQ s * tiltQ a s)) := by
        unfold tiltQ compactQ
        field_simp
        ring
      have ht : 0 ≤ tiltQ a s := by unfold tiltQ; positivity
      have ht' : tiltQ a s ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+s^2+a)).mpr
        (by nlinarith [sq_nonneg s])
      rw [he,abs_neg,abs_of_nonneg (pow_nonneg hq.1 _),abs_of_nonneg
        (mul_nonneg ha.le (mul_nonneg hq.1 ht))]
      exact (mul_le_of_le_one_left (mul_nonneg ha.le (mul_nonneg hq.1 ht))
        (pow_le_one₀ hq.1 hq.2)).trans
        (mul_le_of_le_one_right ha.le ((mul_le_of_le_one_left ht hq.2).trans ht'))
    refine ⟨m,?_⟩
    intro a ha
    have h := test_scale (1/a) (test_add m (test_scale (-1) (ih.2 a ha)))
    convert h using 1
    ext s
    rw [pow_succ]
    unfold compactQ tiltQ
    field_simp
    ring

lemma polynomial_test (p : Polynomial ℝ) :
    Test (fun s => p.eval (compactQ s)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact test_add hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact test_scale a (tilt_moment k).1

theorem compact_law (f : ℝ → ℝ) (hf : Continuous f) :
    Test (fun s => f (compactQ s)) := by
  apply test_approx (hf.comp (show Continuous compactQ by
    unfold compactQ;fun_prop (disch:=intros; positivity)))
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he
  exact ⟨_,polynomial_test p,fun s _ => (hp _ (compactQ_range s)).le⟩

def clip (s : ℝ) := min s 2

lemma clipped_test {f : ℝ → ℝ} (hf : Continuous f) :
    Test (fun s => f (clip |s|)) := by
  let u := fun y : ℝ => √(1 / max y (1/5) - 1)
  have hu : Continuous u := by
    unfold u
    fun_prop (disch:=intros; exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  have e (s : ℝ) : u (compactQ s) = clip |s| := by
    unfold u compactQ clip
    by_cases h : |s| ≤ 2
    · rw [max_eq_left (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                          nlinarith [sq_abs s,abs_nonneg s]),
        min_eq_left h,one_div_one_div,add_sub_cancel_left,Real.sqrt_sq_eq_abs]
    · rw [max_eq_right (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                           nlinarith [sq_abs s,abs_nonneg s]),min_eq_right (le_of_not_ge h)]
      norm_num
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  simpa only [Function.comp_apply,e] using compact_law (f ∘ u) (hf.comp hu)

end
end Polar

#print axioms Polar.compactQ_range
#print axioms Polar.tilt_test
#print axioms Polar.tilt_moment
#print axioms Polar.polynomial_test
#print axioms Polar.compact_law
#print axioms Polar.clipped_test
