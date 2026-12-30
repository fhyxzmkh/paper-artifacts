import Paper.Table1PackedReliability
import Paper.Table1ScoreCertificate

set_option autoImplicit false

namespace Paper

open scoped BigOperators

theorem table1CyclicScore_enclosure (P p l : ℕ) [NeZero P] (hw : 0 < p+l)
    {z mass dot : ℕ} {f : ZMod (P*(P+1)) → ℝ}
    (hSum : ∑ i, f i = 1) (hLow : PackedLowerMass (2^p) (2^(p+l)) z f)
    (hSize : (P*(P+1))^2 < 2^(p+l)-1)
    (hQB : 2^p < 2^(p+l)-1)
    (hBudget : 2^p*(2*(P*(P+1))) < 2^(p+l)-1)
    (hData : (z%(2^(p+l)-1),packedBlockScoreNumerator P (P+1) (p+l) z) = (mass,dot)) :
    let observed := (dot : ℝ)/(2*(2 : ℝ)^p)
    let E := ∑ i, f i * table1PeriodicScore (adjacentBlockEquiv P i)
    observed ≤ E ∧ E-observed ≤ 1-(mass : ℝ)/(2 : ℝ)^p := by
  let e := adjacentBlockEquiv P
  let g : ZMod (P*(P+1)) → ℕ := fun i => table1ReverseScore (e (-i))
  have hG (i : ZMod (P*(P+1))) : (g i : ℝ)/2 = table1PeriodicScore (e i) := by
    change (table1ReverseScore (e (-i)) : ℝ)/2 = _
    rw [table1ReverseScore_eq_periodic, map_neg, neg_neg]
  have hGRev : (fun i => g (-i)) = fun i => table1ReverseScore (e i) := by
    funext i
    simp [g]
  have hScore := PackedLowerMass.score (pow_pos (by decide : 0 < (2 : ℕ)) p)
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne') hQB hBudget hSum hLow g
      (fun i => table1ReverseScore_le_two _)
  dsimp only at hScore ⊢
  simp_rw [hG] at hScore
  have hnum : (z * packCyclicDigits (2^(p+l)) (fun i => g (-i))) % ((2^(p+l))^(P*(P+1))-1) % 2^(p+l) = dot := by
    rw [hGRev, ← packedBlockScore_eq_pack P (p+l) hw hSize]
    exact congrArg Prod.snd hData
  have hmass : z % (2^(p+l)-1) = mass := congrArg Prod.fst hData
  rw [hnum, hmass] at hScore
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hScore

end Paper

