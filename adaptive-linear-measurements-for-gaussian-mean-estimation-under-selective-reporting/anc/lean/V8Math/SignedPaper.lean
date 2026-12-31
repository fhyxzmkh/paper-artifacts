import V8Math.SignedRealRisk
import V8Math.SignedInversion
import V8Math.TargetBudget

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace V8.RealModel
noncomputable section

theorem signed_adaptive_risk_upper {N k : ℕ} {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hN : 200 ≤ (N:ℝ)*ε^2) (hk : (k:ℝ)*ε^2 ∈ Icc (0.45:ℝ) 1.5) :
    cappedBatchMinimax N (k+2) 2 ε ≤ capSquare ε*signedAdaptiveFactor (k*ε^2) := by
  obtain ⟨hk0,h4,hns,h2⟩ := signed_adaptive_budget_domain he hN hk
  let n := N-4*k
  let y := min (0.8*((k:ℝ)*ε^2)) 1
  have hsum : n+4*k=N := Nat.sub_add_cancel h4
  rw [← hsum]
  apply (signed_adaptive_batch_upper h2 y ε).trans
  apply csSup_le (planLosses_nonempty _ _ he.1.le)
  rintro _ ⟨μ,hμ,P,hP,rfl⟩
  exact signed_adaptive_raw_risk (show 0 < n by omega) hk0 he hns hμ hP

theorem signed_fixed_risk_upper {n k : ℕ} {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hn : 2 ≤ n) (hns : 175 ≤ (n:ℝ)*ε^2) (hks : 6 ≤ (k:ℝ)*ε^2) :
    cappedBatchMinimax (n+4*k) (2*k+1) 1 ε ≤ capSquare ε*0.84 := by
  apply (signed_fixed_batch_upper hn ε).trans
  apply csSup_le (planLosses_nonempty _ _ he.1.le)
  rintro _ ⟨μ,hμ,P,hP,rfl⟩
  exact signed_fixed_raw_risk (show 0 < n by omega) he hns hks hμ hP

theorem signed_fixed_budget_exists {N : ℕ} {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hN : 200 ≤ (N:ℝ)*ε^2) :
    ∃ m ≤ N, cappedBatchMinimax N m 1 ε ≤ capSquare ε*0.84 := by
  let s := ε^2
  let k := ⌈(6:ℝ)/s⌉₊
  have hs : 0 < s := sq_pos_of_pos he.1
  have hs' : s ≤ 0.015^2 := pow_le_pow_left₀ he.1.le he.2 2
  have hk₁ : 6 ≤ (k:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hk₂ : (k:ℝ)*s < 6+s := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (6:ℝ)/s)
    have h' := mul_lt_mul_of_pos_right h hs
    rwa [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at h'
  have h4r : 4*(k:ℝ) ≤ N := le_of_mul_le_mul_right (by change _ ≤ (N:ℝ)*s at hN ⊢; linarith) hs
  have h4 : 4*k ≤ N := by exact_mod_cast h4r
  let n := N-4*k
  have hns : 175 ≤ (n:ℝ)*s := by
    unfold n
    rw [Nat.cast_sub h4,Nat.cast_mul,Nat.cast_ofNat]
    change _ ≤ (N:ℝ)*s at hN
    linarith
  have hn : 2 ≤ n := by
    have hn' := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg n)
    have h : (2:ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hsum : n+4*k=N := Nat.sub_add_cancel h4
  refine ⟨2*k+1,by omega,?_⟩
  rw [← hsum]
  exact signed_fixed_risk_upper he hn hns hk₁

theorem signed_first_comparison {N m : ℕ} {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hN : 200 ≤ (N:ℝ)*ε^2)
    (hlam : ((m:ℝ)-2)*ε^2 ∈ Icc (0.45:ℝ) 0.95) :
    cappedBatchMinimax N m 2 ε < cappedBatchMinimax N (2*m) 1 ε := by
  let k := m-2
  have hmr : (2:ℝ) ≤ m := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sq_nonneg ε)
    linarith only [hh,hlam.1]
  have hm₂ : 2 ≤ m := by exact_mod_cast hmr
  have hmk : m = k+2 := by omega
  have hLam := hlam
  have heqK : (k:ℝ)*ε^2 = ((m:ℝ)-2)*ε^2 := by
    unfold k
    rw [Nat.cast_sub hm₂,Nat.cast_ofNat]
  rw [← heqK] at hLam
  rw [hmk]
  have hu := signed_adaptive_risk_upper he hN ⟨hLam.1,hLam.2.trans (by norm_num)⟩
  have hε2 := pow_le_pow_left₀ he.1.le he.2 2
  have hvr : 0.03045*((↑(2*(k+2)):ℝ)*ε^2) ≤ 0.06 := by
    push_cast
    linarith only [hLam.2,hε2]
  have hLower := signed_capped_batch_fixed_strict (N := N) he.1 he.2 (by omega) hvr
  have hb := signed_first_range_budget_gap hLam ⟨he.1.le,he.2⟩
  have hmon := signed_fixedFactor_antitone (by positivity : 0 ≤ (↑(2*(k+2)):ℝ)*ε^2)
    (show (↑(2*(k+2)):ℝ)*ε^2 ≤ 2*((k:ℝ)*ε^2+3*ε^2) from by push_cast; nlinarith only [sq_nonneg ε])
  have hc : 0 < capSquare ε := mul_pos (sq_pos_of_pos biasUnit_pos) (sq_pos_of_pos he.1)
  exact hu.trans_lt ((mul_lt_mul_of_pos_left (hb.trans_le hmon) hc).trans hLower)

theorem signed_second_comparison {N m : ℕ} {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hN : 200 ≤ (N:ℝ)*ε^2)
    (hlam : ((m:ℝ)-2)*ε^2 ∈ Icc (1.3:ℝ) 1.5) :
    cappedBatchMinimax N m 2 ε < 0.9*cappedBatchMinimax N m 1 ε := by
  let k := m-2
  have hmr : (2:ℝ) ≤ m := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sq_nonneg ε)
    linarith only [hh,hlam.1]
  have hm₂ : 2 ≤ m := by exact_mod_cast hmr
  have hmk : m = k+2 := by omega
  have hLam := hlam
  have heqK : (k:ℝ)*ε^2 = ((m:ℝ)-2)*ε^2 := by
    unfold k
    rw [Nat.cast_sub hm₂,Nat.cast_ofNat]
  rw [← heqK] at hLam
  rw [hmk]
  have hu := signed_adaptive_risk_upper he hN ⟨(by norm_num : (0.45:ℝ) ≤ 1.3).trans hLam.1,hLam.2⟩
  have hε2 := pow_le_pow_left₀ he.1.le he.2 2
  have hvr : 0.03045*((↑(k+2):ℝ)*ε^2) ≤ 0.06 := by push_cast; linarith only [hLam.2,hε2]
  have hLower := signed_capped_batch_fixed_strict (N := N) he.1 he.2 (by omega) hvr
  have hb := signed_second_range_budget_gap hLam ⟨he.1.le,he.2⟩
  have heq : (k:ℝ)*ε^2+2*ε^2 = (↑(k+2):ℝ)*ε^2 := by push_cast; ring
  rw [heq] at hb
  have hc : 0 < capSquare ε := mul_pos (sq_pos_of_pos biasUnit_pos) (sq_pos_of_pos he.1)
  refine hu.trans_lt ((mul_lt_mul_of_pos_left hb hc).trans ?_)
  rw [mul_left_comm (capSquare ε)]
  exact mul_lt_mul_of_pos_left hLower (by norm_num)

def signedTargetBudget (N r : ℕ) (ε R : ℝ) : WithTop ℕ :=
  leastBudget (fun m => m ≤ N ∧ cappedBatchMinimax N m r ε ≤ capSquare ε*R)

theorem signed_target_budget_comparison {N : ℕ} {ε R : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hN : 200 ≤ (N:ℝ)*ε^2) (hR : R ∈ Icc (0.86:ℝ) 0.93) :
    ∃ a b : ℕ, signedTargetBudget N 2 ε R = (a:WithTop ℕ) ∧
      signedTargetBudget N 1 ε R = (b:WithTop ℕ) ∧ 2*a < b := by
  obtain ⟨k,hk,hku,hkr⟩ := signed_integer_coverage he hR
  have hdom : (k:ℝ)*ε^2 ∈ Icc (0.45:ℝ) 1.5 := ⟨hk.1,hk.2.trans (by norm_num)⟩
  obtain ⟨hk0,h4,hns,h2⟩ := signed_adaptive_budget_domain he hN hdom
  let m := k+2
  have hm : m ≤ N := by omega
  have hc : 0 < capSquare ε := mul_pos (sq_pos_of_pos biasUnit_pos) (sq_pos_of_pos he.1)
  let A := fun j : ℕ => j ≤ N ∧ cappedBatchMinimax N j 2 ε ≤ capSquare ε*R
  let F := fun j : ℕ => j ≤ N ∧ cappedBatchMinimax N j 1 ε ≤ capSquare ε*R
  have ha : ∃ j, A j := ⟨m,hm,(signed_adaptive_risk_upper he hN hdom).trans
    (mul_le_mul_of_nonneg_left hku hc.le)⟩
  obtain ⟨j,hj,hF⟩ := signed_fixed_budget_exists he hN
  have hb : ∃ j, F j := ⟨j,hj,hF.trans (mul_le_mul_of_nonneg_left
    ((by norm_num : (0.84:ℝ) ≤ 0.86).trans hR.1) hc.le)⟩
  let a := @Nat.find A (fun j => Classical.propDecidable (A j)) ha
  let b := @Nat.find F (fun j => Classical.propDecidable (F j)) hb
  have hal : a ≤ m := @Nat.find_min' A (fun j => Classical.propDecidable (A j)) ha m ⟨hm,(signed_adaptive_risk_upper he hN hdom).trans
    (mul_le_mul_of_nonneg_left hku hc.le)⟩
  have hbl : 2*m < b := by
    by_contra! bLe
    have hB : F b := @Nat.find_spec F (fun j => Classical.propDecidable (F j)) hb
    have hvc := pow_le_pow_left₀ he.1.le he.2 2
    have hs : (b:ℝ)*ε^2 ≤ 2*((k:ℝ)+2)*ε^2 := by
      have hb' : (b:ℝ) ≤ (↑(2*m):ℝ) := by exact_mod_cast bLe
      unfold m at hb'
      push_cast at hb'
      exact mul_le_mul_of_nonneg_right hb' (sq_nonneg ε)
    have hvm : 0.03045*((b:ℝ)*ε^2) ≤ 0.06 := by linarith only [hs,hk.2,hvc]
    have hmon := signed_fixedFactor_antitone (by positivity : 0 ≤ (b:ℝ)*ε^2) hs
    have hmiss : capSquare ε*R < cappedBatchMinimax N b 1 ε := by
      have h1 := mul_lt_mul_of_pos_left (hkr.trans_le hmon) hc
      have hlower : capSquare ε*signedFixedFactor (b*ε^2) ≤ cappedBatchMinimax N b 1 ε := by
        by_cases hzero : b=0
        · rw [capped_batch_fixed,hzero]
          have h := signed_cap_fixed_lower (N := N) (l := 0) he.1 he.2
          simpa [signedFixedFactor,signedBayesFactor] using h
        · exact (signed_capped_batch_fixed_strict he.1 he.2 (Nat.pos_of_ne_zero hzero) hvm).le
      exact h1.trans_le hlower
    exact (not_le.mpr hmiss) hB.2
  refine ⟨a,b,?_,?_,by omega⟩
  · unfold signedTargetBudget
    change leastBudget A = (a:WithTop ℕ)
    simp only [leastBudget,dite_eq_left ha,a]
  · unfold signedTargetBudget
    change leastBudget F = (b:WithTop ℕ)
    simp only [leastBudget,dite_eq_left hb,b]

theorem signed_example_actual :
    cappedBatchMinimax 1000000 2900 2 0.015 < 0.00012876 ∧
      0.00012921 < cappedBatchMinimax 1000000 5800 1 0.015 ∧
      0.00013629 < cappedBatchMinimax 1000000 2900 1 0.015 ∧
      cappedBatchMinimax 1000000 2900 2 0.015 <
        0.945*cappedBatchMinimax 1000000 2900 1 0.015 := by
  have hu₀ := signed_adaptive_risk_upper (N := 1000000) (k := 2898)
    (show (0.015:ℝ) ∈ Ioc (0:ℝ) 0.015 from by constructor <;> norm_num)
    (by norm_num) (by constructor <;> norm_num)
  have hu : cappedBatchMinimax 1000000 2900 2 0.015 ≤ capSquare 0.015*signedAdaptiveFactor 0.65205 := by
    rw [show (0.65205:ℝ) = ((2898:ℕ):ℝ)*0.015^2 by norm_num]
    exact hu₀
  have hL := signed_example_lower_bounds
  have hB := signed_example_bounds
  refine ⟨hu.trans_lt hB.1,hL.1,hL.2,?_⟩
  have hb := signed_capped_batch_fixed_strict (N := 1000000) (l := 2900)
    (show 0 < (0.015:ℝ) by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < signedFixedFactor (2900*0.015^2) := by norm_num [signedFixedFactor]
  have hR := (div_lt_iff₀ hpos).mp hB.2.2.2
  have hc : 0 < capSquare 0.015 := by unfold capSquare; have := biasUnit_pos; positivity
  exact hu.trans_lt ((mul_lt_mul_of_pos_left hR hc).trans
    (by rw [mul_left_comm (capSquare 0.015)]; exact mul_lt_mul_of_pos_left hb (by norm_num)))

theorem signed_example_budget_ranges (m : ℕ) :
    (2002 ≤ m ∧ m ≤ 4224 →
      cappedBatchMinimax 1000000 m 2 0.015 < cappedBatchMinimax 1000000 (2*m) 1 0.015) ∧
    (5780 ≤ m ∧ m ≤ 6668 →
      cappedBatchMinimax 1000000 m 2 0.015 < 0.9*cappedBatchMinimax 1000000 m 1 0.015) := by
  have he : (0.015:ℝ) ∈ Ioc (0:ℝ) 0.015 := by constructor <;> norm_num
  constructor
  · rintro ⟨hm₀,hm₁⟩
    have hm₀' : (2002:ℝ) ≤ m := by exact_mod_cast hm₀
    have hm₁' : (m:ℝ) ≤ 4224 := by exact_mod_cast hm₁
    exact signed_first_comparison he (by norm_num) ⟨by linarith,by linarith⟩
  · rintro ⟨hm₀,hm₁⟩
    have hm₀' : (5780:ℝ) ≤ m := by exact_mod_cast hm₀
    have hm₁' : (m:ℝ) ≤ 6668 := by exact_mod_cast hm₁
    exact signed_second_comparison he (by norm_num) ⟨by linarith,by linarith⟩

end
end V8.RealModel
