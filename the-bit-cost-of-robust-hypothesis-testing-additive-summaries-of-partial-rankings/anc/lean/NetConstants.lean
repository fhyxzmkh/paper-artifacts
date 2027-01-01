import NetProbability
open Finset Module MeasureTheory
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k d h : ℕ} {S Ω : Type} [Fintype S] [MeasurableSpace Ω]

theorem net_budget {s : ℝ} (hs : 1000 ≤ s) (hk : 50000*(k:ℝ) ≤ s^2)
    (hh : 2048*(h:ℝ) ≤ s^2) (N : Finset (Vec (Fin h))) (hn : N.card ≤ 129^h) :
    1/2 + ((k.choose (k-d):ℝ)*N.card)*(2*Real.exp (-(s*(s-1))/400)) < 1 := by
  have hc : (k.choose (k-d):ℝ) ≤ Real.exp k := by
    have h0 : k.choose (k-d) ≤ 2^k := by
      have ha := card_le_univ (powersetCard (k-d) (univ : Finset (Fin k)))
      simpa [card_powersetCard,Fintype.card_finset] using ha
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have ht := pow_le_pow_left₀ (by norm_num) h1 k
    rw [← Real.exp_natCast_mul,mul_one] at ht
    exact le_trans (by exact_mod_cast h0) ht
  have hb : (N.card:ℝ) ≤ Real.exp (h*5:ℝ) := by
    have h1 : (129:ℝ) ≤ Real.exp 5 := by
      have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20+1)
        (Real.add_one_le_exp (1/20)) 100
      rw [← Real.exp_natCast_mul] at hh'; norm_num at hh';linarith
    have ht := pow_le_pow_left₀ (by norm_num) h1 h
    rw [← Real.exp_natCast_mul] at ht
    exact le_trans (by exact_mod_cast hn) ht
  have he : (k:ℝ)+h*5 + -(s*(s-1))/400 < -2 := by
    nlinarith only [hk,hh,hs,sq_nonneg (s-1000)]
  have ht := Real.exp_lt_exp.mpr he
  rw [Real.exp_add,Real.exp_add,Real.exp_neg 2] at ht
  have hu : 4 ≤ Real.exp 2 := by
    have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) 2
    rw [← Real.exp_natCast_mul] at h0;norm_num at h0;exact h0
  have hq := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hu
  rw [one_div,one_div] at hq
  have hv := ht.trans_le hq
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul hc hb (by positivity) (by positivity))
    (Real.exp_pos (-(s*(s-1))/400)).le
  linarith only [hv,hw]

/-- The numerical regime of the several-direction construction.
The probabilistic inputs involve one global maximum and one fixed
omitted set and unit vector at a time. -/
theorem explicit_net_lists (hd : 3 ≤ d) (hk : d ≤ k) (p : Fin k → ℝ) (u : ℝ)
    (hp : tailConst p d u) (hs : strictList p d u) (group : ListD k d → S)
    {s : ℝ} (_he : s = (k:ℝ)-d) (hl : 1000 ≤ s) (hlarge : 50000*(k:ℝ) ≤ s^2)
    (hh : 2048*(h:ℝ) ≤ s^2)
    {N : Finset (Vec (Fin h))} (hn : cover N (1/64)) (hc : N.card ≤ 129^h)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Fin h → Vec (Pair k))
    (ht : μ.real {w | ¬targets (A w) ((33/100)*s^2)} ≤ 1/2)
    (hu : ∀ U : Finset (Fin k), U.card = k-d → ∀ v : Vec (Fin h), radius v = 1 →
      μ.real {w | ¬tests U v (A w) ((348/1000)*s^2) ((45/100)*s^2)} ≤
        2 * Real.exp (-(s*(s-1))/400)) :
    rationalRank (countsBy (listRanks hk) d group) (differences (laws (listRanks hk) p))
      + h ≤ (k-1).choose 2 := by
  have hz : 0 < s := by linarith
  exact random_net hd hk p u hp hs group hn (by norm_num) (by norm_num)
    (by positivity : 0 ≤ (45/100:ℝ)*s^2)
    (lt_trans (show (33/100:ℝ)*s^2 < (34/100:ℝ)*s^2 by linarith [sq_pos_of_pos hz])
      (explicit_gap hz))
    μ A ht (fun U hU v hv => hu U hU v (hn.1 v hv)) (net_budget hl hlarge hh N hc)

#print axioms net_budget
#print axioms explicit_net_lists
end Wd
end Certificate