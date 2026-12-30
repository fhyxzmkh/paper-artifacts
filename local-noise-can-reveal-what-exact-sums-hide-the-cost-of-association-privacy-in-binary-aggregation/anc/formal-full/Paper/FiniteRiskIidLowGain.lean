import Paper.FiniteRiskCountStep
import Paper.FiniteRiskEndpointSlope
import Paper.FiniteRiskFrontierBounds
import Paper.ExactRate

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper.ScalarRisk

private noncomputable def countExpectation {n : ℕ} (g : ℝ)
    (f : Fin (n+1) → ℝ) (r : Fin (n+1)) : ℝ :=
  ∑ k, scalarMass n g r k * f k

private theorem countExpectation_from_zero {n : ℕ} {g L : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (f : Fin (n+1) → ℝ)
    (hf : ∀ k : Fin n, f k.succ - f k.castSucc ∈ Set.Icc (0 : ℝ) L) (r : Fin (n+1)) :
    countExpectation g f 0 ≤ countExpectation g f r ∧
      countExpectation g f r ≤ countExpectation g f 0 + (r.val : ℝ)*(g*L) := by
  induction r using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hStep := countExpectation_step hg f hf i
    change countExpectation g f i.succ - countExpectation g f i.castSucc ∈
      Set.Icc (0 : ℝ) (g*L) at hStep
    have hLow : countExpectation g f i.castSucc ≤ countExpectation g f i.succ := by
      linarith only [hStep.1]
    have hUpper := ih.2
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc] at hUpper ⊢
    exact ⟨ih.1.trans hLow, by linarith only [hUpper, hStep.2]⟩

private theorem countRisk_expand {n : ℕ} (g : ℝ) (d : Fin (n+1) → ℝ) (r : Fin (n+1)) :
    squaredError (scalarMass n g) (scalarTarget n) d r =
      countExpectation g (fun k => (d k)^2) r -
        2*scalarTarget n r*countExpectation g d r + (scalarTarget n r)^2 := by
  let m := scalarMass n g r
  let t := scalarTarget n r
  have hMass : ∑ k, m k = 1 := countMass_sum g (representative r)
  unfold squaredError countExpectation
  change (∑ k, m k*(d k-t)^2) = (∑ k, m k*(d k)^2) - 2*t*(∑ k, m k*d k) + t^2
  have he (k : Fin (n+1)) :
      m k*(d k-t)^2 = m k*(d k)^2 - 2*t*(m k*d k) + m k*t^2 := by ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hMass, one_mul]

private theorem count_sum_rev (n : ℕ) (f : Fin (n+1) → ℝ) :
    (∑ j : Fin (n+1), f j) = ∑ j : Fin (n+1), f j.rev := by
  refine Fintype.sum_equiv Fin.revPerm f (fun j => f j.rev) ?_
  intro j
  rw [Fin.revPerm_apply, Fin.rev_rev]

/-- At sufficiently small gain the symmetric endpoint posterior achieves its largest
squared risk at the endpoints of the empirical count grid. -/
theorem endpointPosterior_risk_le_zero {n : ℕ} (hn : 0 < n) {g : ℝ}
    (hg₀ : 0 ≤ g) (hg₁ : g < 1) (hSmall : 3*(n : ℝ)*g^2 ≤ 1/2) (r : Fin (n+1)) :
    squaredError (scalarMass n g) (scalarTarget n) (endpointPosterior n g) r ≤
      squaredError (scalarMass n g) (scalarTarget n) (endpointPosterior n g) 0 := by
  let d := endpointPosterior n g
  let E := countExpectation g d
  let E₂ := countExpectation g (fun k => (d k)^2)
  have hGain : g ∈ Set.Icc (0 : ℝ) 1 := ⟨hg₀, hg₁.le⟩
  have hD (k : Fin (n+1)) : d k ∈ Set.Icc (0 : ℝ) 1 :=
    posteriorMean_mem_unitInterval
      (fun i => Rat.cast_nonneg.mpr (ratEndpointPrior_nonneg n i))
      (fun i j => countMass_nonneg hGain (representative i) j) scalarTarget_mem
      (fun _ => ⟨by norm_num, by norm_num⟩) k
  have hDStep (k : Fin n) : d k.succ-d k.castSucc ∈ Set.Icc (0 : ℝ) g :=
    endpointPosterior_step hn hg₀ hg₁ k
  have hD₂Step (k : Fin n) :
      (d k.succ)^2-(d k.castSucc)^2 ∈ Set.Icc (0 : ℝ) (2*g) := by
    have hd := hDStep k
    have hs : 0 ≤ d k.succ+d k.castSucc := add_nonneg (hD _).1 (hD _).1
    have hs' : d k.succ+d k.castSucc ≤ 2 := by linarith only [(hD k.succ).2, (hD k.castSucc).2]
    have hh : (d k.succ)^2-(d k.castSucc)^2 =
        (d k.succ-d k.castSucc)*(d k.succ+d k.castSucc) := by ring
    rw [hh]
    constructor
    · exact mul_nonneg hd.1 hs
    · simpa only [mul_comm g 2] using mul_le_mul hd.2 hs' hs hg₀
  have hE (j : Fin (n+1)) : E 0 ≤ E j ∧ E j ≤ E 0 + (j.val : ℝ)*g^2 := by
    simpa only [E, pow_two] using countExpectation_from_zero hGain d hDStep j
  have hE₂ (j : Fin (n+1)) : E₂ j ≤ E₂ 0 + (j.val : ℝ)*(g*(2*g)) :=
    (countExpectation_from_zero hGain _ hD₂Step j).2
  have hReflect (j : Fin (n+1)) : d j.rev = 1-d j :=
    scalarPosterior_reflect hn g (fun k => congrArg (fun p : ℚ => (p : ℝ)) (ratEndpointPrior_reflect n k)) j
  have hEnd : E (Fin.last n) = 1-E 0 := by
    unfold E countExpectation
    calc
      _ = ∑ j : Fin (n+1), scalarMass n g (Fin.last n) j.rev * d j.rev :=
        count_sum_rev n (fun j => scalarMass n g (Fin.last n) j * d j)
      _ = ∑ j : Fin (n+1), scalarMass n g 0 j * (1-d j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hReflect]
        simpa only [Fin.rev_zero] using congrArg (fun w : ℝ => w*(1-d j))
          (scalarMass_reflect g (0 : Fin (n+1)) j)
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, scalarMass, countMass_sum]
  have hMean : 1-(n : ℝ)*g^2 ≤ 2*E 0 := by
    have h := (hE (Fin.last n)).2
    rw [hEnd, Fin.val_last] at h
    linarith only [h]
  have hHalf (j : Fin (n+1)) (hj : j.val ≤ n/2) :
      squaredError (scalarMass n g) (scalarTarget n) d j ≤
        squaredError (scalarMass n g) (scalarTarget n) d 0 := by
    let t := scalarTarget n j
    have ht₀ : 0 ≤ t := (scalarTarget_mem j).1
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have ht₁ : t ≤ 1/2 := by
      have hCast : 2*(j.val : ℝ) ≤ n := by exact_mod_cast (show 2*j.val ≤ n by omega)
      unfold t scalarTarget
      apply (div_le_iff₀ hnR).2
      linarith only [hCast]
    have hNT : t*(n : ℝ) = (j.val : ℝ) := by
      unfold t scalarTarget
      exact div_mul_cancel₀ _ hnR.ne'
    have hCoeff : 2*(n : ℝ)*g^2+t ≤ 2*E j := by
      linarith only [hSmall, ht₁, hMean, (hE j).1]
    have hCoeffMul := mul_le_mul_of_nonneg_left hCoeff ht₀
    have hE₂' : E₂ j ≤ E₂ 0 + 2*t*n*g^2 := by
      apply (hE₂ j).trans_eq
      rw [← hNT]
      ring
    have hZero : scalarTarget n (0 : Fin (n+1)) = 0 := by simp [scalarTarget]
    rw [countRisk_expand, countRisk_expand, hZero]
    change E₂ j - 2*t*E j + t^2 ≤ E₂ 0 - 2*0*E 0 + (0 : ℝ)^2
    nlinarith only [hCoeffMul, hE₂']
  by_cases hr : r.val ≤ n/2
  · exact hHalf r hr
  · have hrev : r.rev.val ≤ n/2 := by simp only [Fin.val_rev]; omega
    have href :=
      scalarPosteriorRisk_reflect hn g (p := fun k => (ratEndpointPrior n k : ℝ)) (fun k => congrArg (fun p : ℚ => (p : ℝ)) (ratEndpointPrior_reflect n k)) r
    exact href.symm.trans_le (hHalf r.rev hrev)

end Paper.ScalarRisk

namespace Paper

open ScalarRisk

/-- The endpoint posterior has exactly zero Bayes sandwich gap at small gain. -/
theorem endpoint_frontier_posterior_gap_zero {n : ℕ} (hn : 0 < n) {g : ℝ}
    (hg₀ : 0 ≤ g) (hg₁ : g < 1) (hSmall : 3*(n : ℝ)*g^2 ≤ 1/2) :
    (frontierPosteriorRisks n g (ratEndpointPrior n)).2 -
      (frontierPosteriorRisks n g (ratEndpointPrior n)).1 = 0 := by
  let d := endpointPosterior n g
  let m := scalarMass n g
  let t := scalarTarget n
  let p := fun r => (ratEndpointPrior n r : ℝ)
  have hm : worstError m t d = squaredError m t d 0 :=
    le_antisymm (worstError_le _ _ _ (endpointPosterior_risk_le_zero hn hg₀ hg₁ hSmall))
      (squaredError_le_worstError _ _ _ _)
  have hRef : squaredError m t d (Fin.last n) = squaredError m t d 0 := by
    have h := scalarPosteriorRisk_reflect hn g (p := fun k => (ratEndpointPrior n k : ℝ))
      (fun k => congrArg (fun p : ℚ => (p : ℝ)) (ratEndpointPrior_reflect n k)) (0 : Fin (n+1))
    rw [Fin.rev_zero] at h
    exact h
  have hP : priorError p m t d = squaredError m t d 0 := by
    unfold p priorError
    rw [endpointPrior_expectation hn.ne', hRef]
    ring
  change worstError m t d - priorError p m t d = 0
  rw [hm,hP,sub_self]

theorem independentRiskGap_256_of_le_1024 {n : ℕ} (hn : 0 < n) (hN : n ≤ 1024) :
    (frontierPosteriorRisks n (equalGain 4 256) (ratEndpointPrior n)).2 -
      (frontierPosteriorRisks n (equalGain 4 256) (ratEndpointPrior n)).1 = 0 := by
  obtain ⟨hLo,hHi⟩ := equalGain_bounds (ε := 4) (T := 256) (by norm_num) (by norm_num)
  apply endpoint_frontier_posterior_gap_zero hn hLo.le hHi
  have hG : equalGain 4 256 ≤ (1/128 : ℝ) :=
    (equalGain_le_div (ε := 4) (T := 256) (by norm_num) (by norm_num)).trans (by norm_num)
  have hnR : (n : ℝ) ≤ 1024 := by exact_mod_cast hN
  calc
    _ ≤ 3*(1024 : ℝ)*(1/128 : ℝ)^2 := by gcongr
    _ ≤ _ := by norm_num

theorem independentRiskGap_512_256 :
    (frontierPosteriorRisks 512 (equalGain 4 256) (ratEndpointPrior 512)).2 -
      (frontierPosteriorRisks 512 (equalGain 4 256) (ratEndpointPrior 512)).1 < 113/10^9 := by
  rw [independentRiskGap_256_of_le_1024 (by decide) (by decide)]
  norm_num

theorem independentRiskGap_1024_256 :
    (frontierPosteriorRisks 1024 (equalGain 4 256) (ratEndpointPrior 1024)).2 -
      (frontierPosteriorRisks 1024 (equalGain 4 256) (ratEndpointPrior 1024)).1 < 113/10^9 := by
  rw [independentRiskGap_256_of_le_1024 (by decide) (by decide)]
  norm_num

end Paper