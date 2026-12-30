import Paper.FairLikelihood
import Paper.FairCount

set_option autoImplicit false

namespace Paper

variable {T : ℕ} {m : Fin T → ℕ}

/-- The conditional marked row is a product of its individual conditional bit laws. -/
theorem markedFiberAverage_atom (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (u : Row T) :
    markedFiberAverage a i k (fun v => if v = u then 1 else 0) =
      ∏ t, (1 + selectedRawSigns a i k t * fairCountMean (m t) (k t) * sign (u t)) / 2 := by
  classical
  let v (t : Fin T) := selectedRawSigns a i k t * fairCountMean (m t) (k t)
  have hcoeff (I : Finset (Fin T)) :
      walshCoeff (fun x : Row T => if x = u then 1 else 0) I =
        walshChar I u / (Fintype.card (Row T) : ℝ) := by
    simp [walshCoeff, rawWalsh, ite_mul]
  rw [markedFiberAverage_fourier]
  simp only [hcoeff, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add]
  have hcard : Fintype.card (Row T) = 2 ^ T := by simp [Row]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro I _
  change walshChar I u * (∏ t ∈ I, v t) = ∏ t ∈ I, v t * sign (u t)
  simp only [v, walshChar, Finset.prod_mul_distrib]
  ring

end Paper
