import Paper.HalfCubeAppend
import Paper.TriangularAugmented

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

variable {m T : ℕ}

def halfCubePlusRow (T : ℕ) : Row T := fun _ => true

def halfCubeOddPopulation (b : Bool) (m : ℕ) (W : Finset (Fin T)) : Matrix (2 * m + 1) T :=
  appendOneRow (if b then blockPopulationB m W else blockPopulationA m T) (halfCubePlusRow T)

theorem halfCubeOddPopulation_counts (m : ℕ) (W : Finset (Fin T)) :
    counts (halfCubeOddPopulation false m W) = counts (halfCubeOddPopulation true m W) := by
  exact counts_appendOneRow_eq (blockPopulation_sameCounts m W) (halfCubePlusRow T)

noncomputable def halfCubeOddExtra (b : Bool) (V W : Finset (Fin T)) (z : Row T) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := if b then -1 else 1
  WithLp.toLp 2 ![blockSignSum V z / (Real.sqrt (V.card : ℝ) * Real.sqrt 2),
    s * blockSignSum W z / (Real.sqrt (W.card : ℝ) * Real.sqrt 2)]

private def oddBodyReflectEquiv (b : Bool) (W : Finset (Fin T)) :
    Matrix (2 * m) T ≃ Matrix (2 * m) T :=
  if b then (reflectColumns_involutive W).toPerm _ else Equiv.refl _

private def halfCubeOddOutputEquiv (b : Bool) (m : ℕ) (W : Finset (Fin T)) :
    ((Fin m → Row T × Row T) × Row T) ≃ Matrix (2 * m + 1) T :=
  (Equiv.prodCongr ((assembleBlockPairsEquiv m T).trans (oddBodyReflectEquiv b W))
    (Equiv.refl _)).trans (appendOneRowEquiv (2 * m) T)

private theorem halfCubePlusRow_weight (q : MaskLaw T) (z : Row T) :
    q.channel.weight (halfCubePlusRow T) z = q.weight z := by
  change q.weight (maskWith (halfCubePlusRow T) z) = q.weight z
  congr 1
  funext t
  cases h : z t <;> simp [maskWith, halfCubePlusRow, h]

private theorem halfCubeOddOutput_weight (q : MaskLaw T) (b : Bool) (W : Finset (Fin T))
    (x : (Fin m → Row T × Row T) × Row T) :
    outputWeight q.channel (halfCubeOddPopulation b m W) (halfCubeOddOutputEquiv b m W x) =
      (∏ i, q.weight (x.1 i).1 * q.weight (x.1 i).2) * q.weight x.2 := by
  cases b
  · change outputWeight q.channel (appendOneRow (blockPopulationA m T) (halfCubePlusRow T))
      (appendOneRow (assembleBlockPairsEquiv m T x.1) x.2) = _
    rw [outputWeight_appendOneRow, outputWeight_assembleBlockPairs, halfCubePlusRow_weight]
  · change outputWeight q.channel (appendOneRow (reflectColumns W (blockPopulationA m T)) (halfCubePlusRow T))
      (appendOneRow (reflectColumns W (assembleBlockPairsEquiv m T x.1)) x.2) = _
    rw [outputWeight_appendOneRow, outputWeight_reflectColumns,
      outputWeight_assembleBlockPairs, halfCubePlusRow_weight]

private theorem halfCubeOddOutput_sign_iff (b : Bool) (hm : 0 < m) {V W : Finset (Fin T)}
    (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card)
    (x : (Fin m → Row T × Row T) × Row T) :
    (Real.sqrt (m : ℝ))⁻¹ • ((∑ i, halfCubeBlockPair V W (x.1 i)) + halfCubeOddExtra b V W x.2) ∈
      halfCubeQuadrantEvent (if b then -1 else 1) ↔
    aggregateBlockSum V (halfCubeOddOutputEquiv b m W x) *
      aggregateBlockSum W (halfCubeOddOutputEquiv b m W x) < 0 := by
  let dV := Real.sqrt (V.card : ℝ) * Real.sqrt 2
  let dW := Real.sqrt (W.card : ℝ) * Real.sqrt 2
  let α := (Real.sqrt (m : ℝ))⁻¹ / dV
  let β := (Real.sqrt (m : ℝ))⁻¹ / dW
  let Y := (Real.sqrt (m : ℝ))⁻¹ • ∑ i, halfCubeBlockPair V W (x.1 i)
  let y := assembleBlockPairsEquiv m T x.1
  let s : ℝ := if b then -1 else 1
  let Z := (Real.sqrt (m : ℝ))⁻¹ • halfCubeOddExtra b V W x.2
  have hI : 0 < (Real.sqrt (m : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hm))
  have hα : 0 < α := div_pos hI
    (mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hV)) (by positivity))
  have hβ : 0 < β := div_pos hI
    (mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hW)) (by positivity))
  obtain ⟨h0, h1⟩ := halfCubePairSum_coordinates V W x.1
  have hz0 : Z 0 = α * blockSignSum V x.2 := by
    simp [Z, halfCubeOddExtra, α, dV, PiLp.smul_apply]
    ring
  have hz1 : Z 1 = β * (s * blockSignSum W x.2) := by
    cases b <;> simp [Z, halfCubeOddExtra, β, dW, s, PiLp.smul_apply] <;> ring
  let a := aggregateBlockSum V y
  let f := aggregateBlockSum W y
  let av := blockSignSum V x.2
  let ft := blockSignSum W x.2
  have hY0 : (Y + Z) 0 = α * (a + av) := by
    change Y 0 + Z 0 = _
    change Y 0 = α * a at h0
    rw [h0, hz0]
    unfold av
    ring
  have hY1 : (Y + Z) 1 = β * (f + s * ft) := by
    change Y 1 + Z 1 = _
    change Y 1 = β * f at h1
    rw [h1, hz1]
    unfold ft
    ring
  rw [smul_add]
  change (s * ((Y + Z) 0 * (Y + Z) 1) < 0) ↔ _
  rw [hY0, hY1, show s * (α * (a + av) * (β * (f + s * ft))) =
    (α * β) * ((a + av) * (s * (f + s * ft))) by ring]
  have hp (x : ℝ) : (α * β) * x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (mul_pos hα hβ) :
      (α * β) * x < (α * β) * 0 ↔ x < 0)
  rw [hp]
  cases b
  · change ((a + av) * (1 * (f + 1 * ft)) < 0) ↔
      aggregateBlockSum V (appendOneRow y x.2) * aggregateBlockSum W (appendOneRow y x.2) < 0
    simp [aggregateBlockSum_appendOneRow, a, f, av, ft]
  · change ((a + av) * (-1 * (f + -1 * ft)) < 0) ↔
      aggregateBlockSum V (appendOneRow (reflectColumns W y) x.2) *
        aggregateBlockSum W (appendOneRow (reflectColumns W y) x.2) < 0
    rw [aggregateBlockSum_appendOneRow, aggregateBlockSum_appendOneRow,
      aggregateBlockSum_reflect_disjoint hVW, aggregateBlockSum_reflect]
    have he : (a + av) * (-1 * (f + -1 * ft)) = (a + av) * (-f + ft) := by ring
    rw [he]

open scoped Classical in
theorem halfCubeOddPopulation_paired_quadrant {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (b : Bool) (hm : 0 < m) {V W : Finset (Fin T)} (hVW : Disjoint V W)
    (hV : 0 < V.card) (hW : 0 < W.card) :
    ((augmentedFiniteProductProbability m (halfCubePairWeight hε hT) (halfCubeBlockPair V W)
      (halfCubeMask hε hT).weight (halfCubeOddExtra b V W)
      (halfCubePairWeight_nonneg hε hT) (halfCubePairWeight_sum hε hT)
      (halfCubeMask hε hT).nonneg (halfCubeMask hε hT).mass :
        Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent (if b then -1 else 1))).toReal =
      expect (halfCubeMask hε hT).channel (halfCubeOddPopulation b m W) (blockOppositeEvent V W) := by
  have hMeas : MeasurableSet (halfCubeQuadrantEvent (if b then -1 else 1)) := by
    unfold halfCubeQuadrantEvent
    exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) =>
      (if b then -1 else (1 : ℝ)) * (u 0 * u 1)) by fun_prop) measurable_const
  rw [augmentedFiniteProductProbability_apply _ _ _ _ _ _ _ _ _ hMeas,
    ENNReal.toReal_sum, expect_eq_sum_outputWeight]
  · refine Fintype.sum_equiv (halfCubeOddOutputEquiv b m W) _ _ fun x => ?_
    rw [halfCubeOddOutput_weight]
    simp only [blockOppositeEvent, ← aggregateBlockSum_eq_countBlockSignSum,
      halfCubeOddOutput_sign_iff b hm hVW hV hW]
    have hn : 0 ≤ (∏ i, halfCubePairWeight hε hT (x.1 i)) * (halfCubeMask hε hT).weight x.2 :=
      mul_nonneg (Finset.prod_nonneg fun i _ => halfCubePairWeight_nonneg hε hT (x.1 i))
        ((halfCubeMask hε hT).nonneg x.2)
    split
    · rw [ENNReal.toReal_ofReal hn]
      simp_all [halfCubePairWeight]
    · simp_all
  · intro x _
    by_cases hh : (Real.sqrt (m : ℝ))⁻¹ •
        ((∑ i, halfCubeBlockPair V W (x.1 i)) + halfCubeOddExtra b V W x.2) ∈
        halfCubeQuadrantEvent (if b then -1 else 1)
    · rw [ite_eq_left hh]
      exact ENNReal.ofReal_ne_top
    · rw [ite_eq_right hh]
      exact ENNReal.zero_ne_top

end Paper
