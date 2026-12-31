import V8Math.CoinAffinity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem affinity_pair_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x y z t : ℝ) :
    4*((y-x)/2)^2*t*(√p*√q)-((y-x)/2)^2*t^2*(p+q) ≤ p*(z-x)^2+q*(z-y)^2 := by
  have ha := sq_nonneg ((z-x)*√p - ((y-x)/2)*t*√q)
  have hb := sq_nonneg ((z-y)*√q + ((y-x)/2)*t*√p)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq] at ha
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq] at hb
  linarith

def bitBayesBound (n : ℕ) (x y p q : ℝ) :=
  ((y-x)/2)^2*(1-bitDistance p q/2)^(2*n)

theorem word_bayes {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (x y : ℝ)
    (n : ℕ) (d : (Fin n → Bool) → ℝ) :
    bitBayesBound n x y p q ≤
    ((∑ z, wordMass p z * (d z-x)^2) + (∑ z, wordMass q z * (d z-y)^2))/2 := by
  let t := (1-bitDistance p q/2)^n
  have h := Finset.sum_le_sum (s := Finset.univ) (fun z _ => affinity_pair_point
    (wordMass_nonneg hp z) (wordMass_nonneg hq z) x y (d z) t)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib,affinity_power hp hq,wordMass_total,wordMass_total] at h
  rw [bitBayesBound,Nat.mul_comm,pow_mul]
  unfold t at h
  linarith

theorem private_word_bayes (n : ℕ) (f : Encoder) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x y : ℝ) (d : (Fin n → Bool) → ℝ) :
    bitBayesBound n x y (∫ z, f.f z ∂P) (∫ z, f.f z ∂Q) ≤
      ((∫ z, (d (f.word n z)-x)^2 ∂privateLaw n P) +
       (∫ z, (d (f.word n z)-y)^2 ∂privateLaw n Q))/2 := by
  rw [coin_word_loss,coin_word_loss]
  exact word_bayes (f.mean_range P) (f.mean_range Q) x y n d

theorem coin_pair_lower {ε x y p q : ℝ} {f : Encoder} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hp : p ∈ bitRange x ε f.f) (hq : q ∈ bitRange y ε f.f)
    (n : ℕ) (d : ℕ → ℝ) :
    bitBayesBound n x y p q ≤ sSup (coinLosses n ε f d) := by
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨Q,hQ,rfl⟩ := hq
  let _ := hP.1
  let _ := hQ.1
  have he := private_word_bayes n f P Q x y (fun z => d (onesCount z))
  simp_rw [word_hits] at he
  have hb := coinLosses_bounded n ε f d
  have h₁ := le_csSup hb (show (∫ z, (d (hits (coinScores f) 0 z)-x)^2 ∂privateLaw n P) ∈
    coinLosses n ε f d from ⟨x,hx,P,hP,rfl⟩)
  have h₂ := le_csSup hb (show (∫ z, (d (hits (coinScores f) 0 z)-y)^2 ∂privateLaw n Q) ∈
    coinLosses n ε f d from ⟨y,hy,Q,hQ,rfl⟩)
  exact he.trans (by linarith only [h₁,h₂])

theorem bit_overlap_lower {ε x y p : ℝ} {f : Encoder} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) (hp : p ∈ bitRange x ε f.f) (hq : p ∈ bitRange y ε f.f)
    (n : ℕ) (d : ℕ → ℝ) :
    ((y-x)/2)^2 ≤ sSup (coinLosses n ε f d) := by
  simpa [bitBayesBound,bitDistance] using coin_pair_lower hx hy hp hq n d

end
end V8.RealModel
