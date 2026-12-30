import Paper.Table1PackedHalf65Budget4Sample10000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1ObservationDivide packedTable1ObservationStrict
  packedTable1PowerMersenne packedBlockRow packedBlockRowFast packedBlockScoreNumerator

private def half10000Observation (c : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let z := packedTable1PowerMersenne 2336 2337 46 50 10000
    (packedBlockRow 2336 2337 96 33 32 c false) (packedBlockRowFast 2336 2337 96 33 32 c true)
  (z % (2^96-1), packedBlockScoreNumerator 2336 2337 96 z)

private theorem half10000Observation_eq (c : ℕ → ℕ → ℕ) :
    packedTable1ObservationStrict 2336 2337 46 50 10000 33 32 c = half10000Observation c := by
  have hSpan : 2337*33+2336*32 < 2336*2337 := by decide
  unfold half10000Observation
  exact (packedTable1ObservationStrict_eq 2336 2337 46 50 10000 33 32 c).trans
    (packedTable1ObservationDivide_eq hSpan 46 50 10000 c)

theorem table1Half65Budget4Sample10000_packedData :
    let z := table1Half65Budget4Sample10000Packed
    (z%(2^96-1), packedBlockScoreNumerator 2336 2337 96 z) =
      (70368679984585, 90017279539565) := by
  let c := table1Half65Budget4Sample10000Input.lowerWord 46 33 32
  have hRaw : packedTable1ObservationStrict 2336 2337 46 50 10000 33 32 c =
      (70368679984585, 90017279539565) := table1Half65Budget4Sample10000_packedData_integer
  have h : half10000Observation c = (70368679984585, 90017279539565) :=
    (half10000Observation_eq c).symm.trans hRaw
  change half10000Observation c = (70368679984585, 90017279539565)
  exact h

end Paper