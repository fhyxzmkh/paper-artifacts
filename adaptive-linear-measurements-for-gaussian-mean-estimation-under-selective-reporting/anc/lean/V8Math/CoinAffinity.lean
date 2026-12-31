import V8Math.CoinWord

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def bitMass (p : ℝ) (b : Bool) := if b then p else 1-p
def wordMass {n : ℕ} (p : ℝ) (z : Fin n → Bool) := ∏ i, bitMass p (z i)
def bitAffinity (p q : ℝ) := √p*√q + √(1-p)*√(1-q)
def bitDistance (p q : ℝ) := (√q-√p)^2+(√(1-p)-√(1-q))^2

variable {p q : ℝ} {n : ℕ}

theorem bitMass_nonneg (hp : p ∈ Icc (0:ℝ) 1) (b : Bool) : 0 ≤ bitMass p b := by
  unfold bitMass
  split
  · exact hp.1
  · exact sub_nonneg.mpr hp.2

theorem wordMass_nonneg (hp : p ∈ Icc (0:ℝ) 1) (z : Fin n → Bool) : 0 ≤ wordMass p z :=
  Finset.prod_nonneg fun _ _ => bitMass_nonneg hp _

theorem wordMass_total (p : ℝ) (n : ℕ) : (∑ z : Fin n → Bool, wordMass p z) = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum (fun _ : Fin n => bitMass p)]
  simp [bitMass]

theorem wordMass_count (p : ℝ) (z : Fin n → Bool) :
    wordMass p z = p^onesCount z*(1-p)^(n-onesCount z) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => z i = true)
  rw [Finset.card_univ,Fintype.card_fin] at h
  simp only [wordMass,bitMass,Finset.prod_ite,Finset.prod_const,onesCount,Finset.sum_boole,
    Nat.cast_id]
  congr 2
  omega

theorem word_singleton (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P]
    (z : Fin n → Bool) :
    (copies (f.single P) n).real {z} = wordMass (∫ x, f.f x ∂P) z := by
  rw [Measure.real_def,copies,Measure.pi_singleton,ENNReal.toReal_prod,wordMass]
  apply Finset.prod_congr rfl
  intro i _
  cases z i
  · exact f.single_prob_false P
  · exact f.single_prob_true P

theorem coin_word_loss (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ)
    (d : (Fin n → Bool) → ℝ) (μ : ℝ) :
    (∫ z, (d (f.word n z)-μ)^2 ∂privateLaw n P) =
      ∑ z, wordMass (∫ x, f.f x ∂P) z * (d z-μ)^2 := by
  have he := preserved_integral (f.word_law P n)
    (f := fun z => (d z-μ)^2) Measurable.of_discrete
  rw [← he,integral_fintype Integrable.of_finite]
  simp only [word_singleton,smul_eq_mul]

theorem coin_count_loss (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ)
    (d : ℕ → ℝ) (μ : ℝ) :
    (∫ z, (d (hits (coinScores f) 0 z)-μ)^2 ∂privateLaw n P) =
      ∑ z : Fin n → Bool, wordMass (∫ x, f.f x ∂P) z * (d (onesCount z)-μ)^2 := by
  simpa only [word_hits] using coin_word_loss f P n (fun z => d (onesCount z)) μ

theorem affinity_eq (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    bitAffinity p q = 1-bitDistance p q/2 := by
  unfold bitAffinity bitDistance
  nlinarith [Real.sq_sqrt hp.1,Real.sq_sqrt hq.1,Real.sq_sqrt (sub_nonneg.mpr hp.2),
    Real.sq_sqrt (sub_nonneg.mpr hq.2)]

theorem affinity_power (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (∑ z : Fin n → Bool, √(wordMass p z)*√(wordMass q z)) = (1-bitDistance p q/2)^n := by
  rw [← affinity_eq hp hq]
  have he (z : Fin n → Bool) : √(wordMass p z)*√(wordMass q z) =
      ∏ i, (√(bitMass p (z i))*√(bitMass q (z i))) := by
    rw [wordMass,wordMass,Real.sqrt_prod _ (fun _ _ => bitMass_nonneg hp _),
      Real.sqrt_prod _ (fun _ _ => bitMass_nonneg hq _),Finset.prod_mul_distrib]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => √(bitMass p b)*√(bitMass q b))]
  simp [bitMass,bitAffinity]

end
end V8.RealModel
