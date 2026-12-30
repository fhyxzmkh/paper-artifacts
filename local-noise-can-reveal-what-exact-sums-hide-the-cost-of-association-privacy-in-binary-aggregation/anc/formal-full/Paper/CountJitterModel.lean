import Paper.SignCountExperiment
import Paper.LatticeRoundExperiment

set_option autoImplicit false

namespace Paper

variable {n : ℕ}

theorem signCountJitterDensity_eq_lattice_count (m : Fin n → ℝ)
    (p : Fin (n+1) → ℝ)
    (hp : ∀ k, p k = independentSignLatticeMass n m (k.val : ℤ)) :
    signCountJitterDensity n m = latticeJitterDensity p (fun k => (k.val : ℤ))
      (signUncenteredOrigin n) (signLatticeSpacing n) := by
  let w (y : Fin n → Bool) := ∏ i, signedBitWeight (m i) (y i)
  have he : p = pushMass binaryCount w := by
    funext k
    rw [hp,independentSignLatticeMass,pushMass]
    apply Finset.sum_congr rfl
    intro y _
    have hcast : (((binaryCount y).val : ℤ) = (k.val : ℤ)) ↔ binaryCount y = k := by
      rw [Int.natCast_inj]
      exact Fin.val_inj
    simp only [hcast,w,eq_comm]
  funext z
  unfold signCountJitterDensity latticeJitterDensity
  rw [he]
  let F (k : Fin (n+1)) := (latticeCell (signUncenteredOrigin n) (signLatticeSpacing n)
    (k.val : ℤ)).indicator (fun _ => (1 : ℝ)) z
  have hEq (r : ℝ) (k : Fin (n+1)) :
      (latticeCell (signUncenteredOrigin n) (signLatticeSpacing n) (k.val : ℤ)).indicator
        (fun _ => r/signLatticeSpacing n) z = (r*F k)/signLatticeSpacing n := by
    unfold F
    by_cases h : z ∈ latticeCell (signUncenteredOrigin n) (signLatticeSpacing n) (k.val : ℤ)
    · simp only [Set.indicator_of_mem h,mul_one]
    · simp only [Set.indicator_of_notMem h,mul_zero,zero_div]
  simp_rw [hEq,← Finset.sum_div,sum_pushMass_expectation,w]

theorem signCountJitterDensity_fixed_count (g : ℝ) (x : Fin n → Bool) :
    signCountJitterDensity n (fun i => g*sign (x i)) =
      latticeJitterDensity (ScalarRisk.countMass g x) (fun k => (k.val : ℤ))
        (signUncenteredOrigin n) (signLatticeSpacing n) :=
  signCountJitterDensity_eq_lattice_count _ _ (countMass_eq_independentSignLatticeMass g x)

theorem signCountJitterDensity_population_count (g θ : ℝ) :
    signCountJitterDensity n (fun _ => g*θ) =
      latticeJitterDensity (Score.observedMass n g θ) (fun k => (k.val : ℤ))
        (signUncenteredOrigin n) (signLatticeSpacing n) :=
  signCountJitterDensity_eq_lattice_count _ _ (scoreObservedMass_eq_independentSignLatticeMass g θ)

end Paper
