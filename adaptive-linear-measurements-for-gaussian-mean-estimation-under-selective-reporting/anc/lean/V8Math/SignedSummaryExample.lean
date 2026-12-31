import V8Math.SignedPaper
import V8Math.TargetPrefix

open Real Set
set_option autoImplicit false
namespace V8.RealModel
noncomputable section

theorem signed_summary_target :
    let ε := (0.015:ℝ)
    let R := (0.000129:ℝ)/capSquare ε
    ∃ m₁ m₂ : ℕ, signedTargetBudget 1000000 1 ε R = (m₁:WithTop ℕ) ∧
      signedTargetBudget 1000000 2 ε R = (m₂:WithTop ℕ) ∧ 5800 < m₁ ∧ m₂ ≤ 2900 := by
  let ε := (0.015:ℝ)
  let R := (0.000129:ℝ)/capSquare ε
  have hε : ε ∈ Ioc (0:ℝ) 0.015 := by norm_num [ε]
  have hCap : 0 < capSquare ε :=
    mul_pos (sq_pos_of_pos biasUnit_pos) (sq_pos_of_pos hε.1)
  have hR : capSquare ε*R = 0.000129 := by dsimp only [R]; field_simp
  have hN : (200:ℝ) ≤ (1000000:ℕ)*ε^2 := by norm_num [ε]
  have hU : cappedBatchMinimax 1000000 2900 2 ε ≤ capSquare ε*R := by
    rw [hR]
    exact signed_example_actual.1.le.trans (by norm_num)
  obtain ⟨n,hn,hFixed⟩ := signed_fixed_budget_exists hε hN
  have hCoeff : capSquare ε ≤ 0.63662*ε^2 :=
    mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (sq_nonneg _)
  have hF : cappedBatchMinimax 1000000 n 1 ε ≤ capSquare ε*R := by
    rw [hR]
    norm_num [ε] at hCoeff
    linarith only [hFixed,hCoeff]
  have h₂ : signedTargetBudget 1000000 2 ε R ≤ (2900:WithTop ℕ) :=
    leastBudget_le_iff.mpr ⟨2900,le_rfl,by decide,hU⟩
  have h₁ : signedTargetBudget 1000000 1 ε R ≤ (n:WithTop ℕ) :=
    leastBudget_le_iff.mpr ⟨n,le_rfl,hn,hF⟩
  obtain ⟨m₂,hm₂,hB₂,_⟩ := leastBudget_exists_of_le h₂
  obtain ⟨m₁,_,hB₁,_,hm₁⟩ := leastBudget_exists_of_le h₁
  refine ⟨m₁,m₂,hB₁,hB₂,?_,hm₂⟩
  by_contra! h
  have hCast : (m₁:ℝ) ≤ 5800 := by exact_mod_cast h
  have hs : (m₁:ℝ)*ε^2 ≤ 5800*ε^2 := mul_le_mul_of_nonneg_right hCast (sq_nonneg _)
  have hm : 0.03045*((m₁:ℝ)*ε^2) ≤ 0.06 := by norm_num [ε] at hs; linarith only [hs]
  have hMono := signed_fixedFactor_antitone (show 0 ≤ (m₁:ℝ)*ε^2 by positivity) hs
  have hLower : capSquare ε*signedFixedFactor (m₁*ε^2) ≤ cappedBatchMinimax 1000000 m₁ 1 ε := by
    by_cases hPos : 0 < m₁
    · exact (signed_capped_batch_fixed_strict hε.1 hε.2 hPos hm).le
    · have hZero : m₁=0 := by omega
      subst m₁
      rw [capped_batch_fixed]
      simpa [signedFixedFactor,signedBayesFactor] using signed_cap_fixed_lower (N:=1000000) (l:=0)
        hε.1 hε.2
  have hMiss := signed_example_bounds.2.1.trans_le
    ((mul_le_mul_of_nonneg_left hMono hCap.le).trans hLower)
  rw [hR] at hm₁
  linarith only [hMiss,hm₁]

end
end V8.RealModel