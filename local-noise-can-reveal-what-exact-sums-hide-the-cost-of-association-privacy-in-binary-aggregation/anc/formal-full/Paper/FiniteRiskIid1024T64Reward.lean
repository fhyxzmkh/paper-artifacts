import Paper.FiniteRiskIid1024T64Grid
import Paper.FiniteRiskPackedBinomialReward

set_option autoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Paper

open ScalarRisk
open scoped BigOperators

private theorem iid1024T64_endpointRisk_of_gridRisk (r : Fin 1025)
    (h : (∑ k, integralCountMass 1024 507073 476351 r k *
       countGridLoss (10^10) (integralEndpointRule 1024 507073 476351 (10^10)) r k) * 10^9 ≤
       112403680 * (507073+476351)^1024 * (1024*10^10)^2) :
    integralEndpointRisk 1024 507073 476351 (10^10) r * (10^9 : ℕ) ≤
      (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2) := by
  have hCast : ((∑ k, integralCountMass 1024 507073 476351 r k *
       countGridLoss (10^10) (integralEndpointRule 1024 507073 476351 (10^10)) r k : ℕ) : ℤ) * (10^9 : ℕ) ≤
       (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2) := by
    have h' : (∑ k, integralCountMass 1024 507073 476351 r k *
       countGridLoss (10^10) (integralEndpointRule 1024 507073 476351 (10^10)) r k) * 10^9 ≤
       112403680 * ((507073+476351)^1024 * (1024*10^10)^2) := by simpa only [mul_assoc] using h
    exact_mod_cast h'
  rw [← endpointRiskRow_eq_intGridSum, ← integralMassRow, ← iid1024T64Grid_exact,
    iid1024T64Grid_eq, endpointRiskRow_eq] at hCast
  exact hCast

private theorem iid1024T64_rule_le (k : Fin 1025) : integralEndpointRule 1024 507073 476351 (10^10) k ≤ 10^10 := by
  have h := iid1024T64Grid_in_scale
  rw [iid1024T64Grid_exact] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨k,rfl⟩))

theorem iid1024T64_upper_of_rewardChunk {i len : ℕ} (hil : i+len ≤ 1025)
    (hChunk : floorCountRewardUpperRange 1024 507073 476351 (10^18) 224
      (10^10) (10^9) 112403680 i len iid1024T64Grid = true)
    (r : Fin 1025) (hLo : i ≤ r.val) (hHi : r.val < i+len) :
    integralEndpointRisk 1024 507073 476351 (10^10) r * (10^9 : ℕ) ≤
      (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2) := by
  rw [iid1024T64Grid_exact] at hChunk
  exact iid1024T64_endpointRisk_of_gridRisk r
    (floorCountRewardUpperRange_of_tests r _ hLo hHi hil iid1024T64_rule_le
      (by decide) (by decide) (by decide) (by decide +kernel) hChunk)

theorem iid1024T64_upper_of_dyadicRewardChunk {i len : ℕ}
    (hChunk : packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 i len iid1024T64Grid = true)
    (r : Fin 1025) (hLo : i ≤ r.val) (hHi : r.val < i+len) :
    integralEndpointRisk 1024 507073 476351 (10^10) r * (10^9 : ℕ) ≤
      (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2) := by
  rw [iid1024T64Grid_exact] at hChunk
  exact iid1024T64_endpointRisk_of_gridRisk r
    (packedBinomialRewardUpperRange_sound r _ hLo hHi iid1024T64_rule_le
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hChunk)

end Paper

