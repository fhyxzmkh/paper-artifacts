import V8Math.WordRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def mutualWord {n : ℕ} (p q : ℝ) (z : BitString n) :=
  ∏ i, min (bitMass p (z i)) (bitMass q (z i))

theorem mutual_sum (p q : ℝ) (n : ℕ) :
    (∑ z : BitString n, mutualWord p q z) = (1-|p-q|)^n := by
  have hh : min p q + min (1-p) (1-q) = 1-|p-q| := by
    rcases le_total p q with h|h
    · rw [min_eq_left h,min_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,min_eq_left (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold mutualWord
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => min (bitMass p b) (bitMass q b))]
  simp [bitMass,hh]

variable {p q x y b : ℝ} {n : ℕ} {d : BitString n → ℝ}

theorem mutual_le (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (z : BitString n) :
    mutualWord p q z ≤ wordMass p z ∧ mutualWord p q z ≤ wordMass q z := by
  have hh (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ min (bitMass p (z i)) (bitMass q (z i)) :=
    le_min (bitMass_nonneg hp _) (bitMass_nonneg hq _)
  exact ⟨Finset.prod_le_prod₀ hh (fun _ _ => min_le_left _ _),
    Finset.prod_le_prod₀ hh (fun _ _ => min_le_right _ _)⟩

theorem mutual_lower (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    1-n*|p-q| ≤ ∑ z : BitString n, mutualWord p q z := by
  rw [mutual_sum]
  have ha : |p-q| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
  simpa only [sub_eq_add_neg,mul_neg] using one_add_mul_le_pow (show -2 ≤ -|p-q| by linarith) n

theorem word_transfer (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-1:ℝ) 1) (hd : ∀ z, d z ∈ Icc (-1:ℝ) 1) :
    wordRisk d x p ≤ wordRisk d x q + 4*n*|p-q| := by
  have h (z : BitString n) : wordMass p z*(d z-x)^2 ≤ wordMass q z*(d z-x)^2 +
      4*(wordMass p z-mutualWord p q z) := by
    obtain ⟨h₁,h₂⟩ := mutual_le hp hq z
    have he : (d z-x)^2 ≤ 4 := by nlinarith [hx.1,hx.2,(hd z).1,(hd z).2]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (d z-x)),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h₁)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,wordMass_total] at ht
  unfold wordRisk
  linarith only [ht,mutual_lower hp hq n]

theorem word_sign (d : BitString n → ℝ) (x h : ℝ) :
    (wordRisk d (x-h) p + wordRisk d (x+h) p)/2 = wordRisk d x p + h^2 := by
  have he (z : BitString n) : wordMass p z*(d z-(x-h))^2 + wordMass p z*(d z-(x+h))^2 =
      2*(wordMass p z*(d z-x)^2) + (2*h^2)*wordMass p z := by ring
  unfold wordRisk
  rw [← Finset.sum_add_distrib]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,wordMass_total]
  ring

end
end V8.RealModel
