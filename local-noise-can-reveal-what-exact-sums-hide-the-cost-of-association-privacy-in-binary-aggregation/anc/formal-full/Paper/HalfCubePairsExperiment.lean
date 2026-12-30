import Paper.HalfCubeTest
import Paper.HalfCubePortmanteau

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Paper

variable {m T : ℕ}

private def blockRowLeft (i : Fin m) : Fin (2 * m) :=
  Fin.cast (by omega) (Fin.castAdd m i)

private def blockRowRight (i : Fin m) : Fin (2 * m) :=
  Fin.cast (by omega) (Fin.natAdd m i)

private def assembleBlockPairs (x : Fin m → Row T × Row T) : Matrix (2 * m) T :=
  fun i => Fin.addCases (fun j => (x j).1) (fun j t => !(x j).2 t)
    (Fin.cast (by omega) i)

@[simp] private theorem assembleBlockPairs_left (x : Fin m → Row T × Row T) (i : Fin m) :
    assembleBlockPairs x (blockRowLeft i) = (x i).1 := by
  simp [assembleBlockPairs, blockRowLeft]

@[simp] private theorem assembleBlockPairs_right (x : Fin m → Row T × Row T) (i : Fin m) :
    assembleBlockPairs x (blockRowRight i) = fun t => !(x i).2 t := by
  change Fin.addCases (motive := fun _ : Fin (m + m) => Row T) (fun j => (x j).1) (fun j t => !(x j).2 t) (Fin.natAdd m i) = _
  rw [Fin.addCases_right]

def assembleBlockPairsEquiv (m T : ℕ) : (Fin m → Row T × Row T) ≃ Matrix (2 * m) T where
  toFun := assembleBlockPairs
  invFun y := fun i => (y (blockRowLeft i), fun t => !(y (blockRowRight i) t))
  left_inv x := by
    funext i
    apply Prod.ext
    · simp
    · funext t
      simp
  right_inv y := by
    funext i
    let j : Fin (m + m) := Fin.cast (by omega) i
    have h : ∀ j : Fin (m + m),
        assembleBlockPairs (fun i => (y (blockRowLeft i), fun t => !(y (blockRowRight i) t)))
          (Fin.cast (by omega) j) = y (Fin.cast (by omega) j) := by
      intro j
      refine Fin.addCases (motive := fun j =>
        assembleBlockPairs (fun i => (y (blockRowLeft i), fun t => !(y (blockRowRight i) t)))
          (Fin.cast (by omega) j) = y (Fin.cast (by omega) j)) ?_ ?_ j
      · intro i
        change assembleBlockPairs _ (blockRowLeft i) = y (blockRowLeft i)
        simp
      · intro i
        change assembleBlockPairs _ (blockRowRight i) = y (blockRowRight i)
        funext t
        simp
    simpa [j] using h j

private theorem sum_blockRowSplit {M : Type*} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ i, f i = (∑ i, f (blockRowLeft i)) + ∑ i, f (blockRowRight i) := by
  calc
    _ = ∑ j : Fin (m + m), f (Fin.cast (by omega) j) :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    _ = _ := Fin.sum_univ_add _

private theorem prod_blockRowSplit {M : Type*} [CommMonoid M] (f : Fin (2 * m) → M) :
    ∏ i, f i = (∏ i, f (blockRowLeft i)) * ∏ i, f (blockRowRight i) := by
  calc
    _ = ∏ j : Fin (m + m), f (Fin.cast (by omega) j) :=
      Fintype.prod_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
    _ = _ := Fin.prod_univ_add _

theorem outputWeight_assembleBlockPairs (q : MaskLaw T) (x : Fin m → Row T × Row T) :
    outputWeight q.channel (blockPopulationA m T) (assembleBlockPairsEquiv m T x) =
      ∏ i, q.weight (x i).1 * q.weight (x i).2 := by
  unfold outputWeight
  rw [prod_blockRowSplit, Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    change q.weight (maskWith (blockPopulationA m T (blockRowLeft i))
      (assembleBlockPairs x (blockRowLeft i))) = q.weight (x i).1
    rw [assembleBlockPairs_left]
    congr 1
    funext t
    have h : (blockRowLeft i).val < m := i.isLt
    cases hv : (x i).1 t <;> simp [maskWith, blockPopulationA, h, hv]
  · apply Finset.prod_congr rfl
    intro i _
    change q.weight (maskWith (blockPopulationA m T (blockRowRight i))
      (assembleBlockPairs x (blockRowRight i))) = q.weight (x i).2
    rw [assembleBlockPairs_right]
    congr 1
    funext t
    have h : ¬ (blockRowRight i).val < m := by
      change ¬ m + i.val < m
      omega
    cases hv : (x i).2 t <;> simp [maskWith, blockPopulationA, h, hv]

theorem aggregateBlockSum_assembleBlockPairs (V : Finset (Fin T)) (x : Fin m → Row T × Row T) :
    aggregateBlockSum V (assembleBlockPairsEquiv m T x) =
      ∑ i, (blockSignSum V (x i).1 - blockSignSum V (x i).2) := by
  change (∑ i, blockSignSum V (assembleBlockPairs x i)) = _
  rw [sum_blockRowSplit, Finset.sum_sub_distrib]
  simp only [assembleBlockPairs_left, assembleBlockPairs_right]
  have hneg (v : Row T) : blockSignSum V (fun t => !(v t)) = -blockSignSum V v := by
    unfold blockSignSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    cases hv : v t <;> norm_num [sign, hv]
  simp only [hneg, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem normalizedPairProjection_zero (V W : Finset (Fin T)) (x : Row T × Row T) :
    (halfCubeBlockPair V W x) 0 =
      (blockSignSum V x.1 - blockSignSum V x.2) / (Real.sqrt (V.card : ℝ) * Real.sqrt 2) := by
  simp [halfCubeBlockPair, normalizedBlockPairProjection, normalizedBlockSignSum]
  ring

private theorem normalizedPairProjection_one (V W : Finset (Fin T)) (x : Row T × Row T) :
    (halfCubeBlockPair V W x) 1 =
      (blockSignSum W x.1 - blockSignSum W x.2) / (Real.sqrt (W.card : ℝ) * Real.sqrt 2) := by
  simp [halfCubeBlockPair, normalizedBlockPairProjection, normalizedBlockSignSum]
  ring

theorem halfCubePairSum_coordinates (V W : Finset (Fin T)) (x : Fin m → Row T × Row T) :
    let y := assembleBlockPairsEquiv m T x
    let Y := (Real.sqrt (m : ℝ))⁻¹ • ∑ i, halfCubeBlockPair V W (x i)
    Y 0 = ((Real.sqrt (m : ℝ))⁻¹ / (Real.sqrt (V.card : ℝ) * Real.sqrt 2)) * aggregateBlockSum V y ∧
    Y 1 = ((Real.sqrt (m : ℝ))⁻¹ / (Real.sqrt (W.card : ℝ) * Real.sqrt 2)) * aggregateBlockSum W y := by
  dsimp only
  constructor
  · change (EuclideanSpace.proj (0 : Fin 2)) ((Real.sqrt (m : ℝ))⁻¹ •
      ∑ i, halfCubeBlockPair V W (x i)) = _
    rw [map_smul, map_sum]
    change (Real.sqrt (m : ℝ))⁻¹ * (∑ i, (halfCubeBlockPair V W (x i)) 0) = _
    simp only [normalizedPairProjection_zero, ← Finset.sum_div, aggregateBlockSum_assembleBlockPairs]
    ring
  · change (EuclideanSpace.proj (1 : Fin 2)) ((Real.sqrt (m : ℝ))⁻¹ •
      ∑ i, halfCubeBlockPair V W (x i)) = _
    rw [map_smul, map_sum]
    change (Real.sqrt (m : ℝ))⁻¹ * (∑ i, (halfCubeBlockPair V W (x i)) 1) = _
    simp only [normalizedPairProjection_one, ← Finset.sum_div, aggregateBlockSum_assembleBlockPairs]
    ring

open scoped Classical in
theorem halfCubePopulationA_paired_quadrant {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (hm : 0 < m) {V W : Finset (Fin T)} (hV : 0 < V.card) (hW : 0 < W.card) (c : ℝ) :
    ((finiteProductProbability m (halfCubePairWeight hε hT) (halfCubeBlockPair V W)
      (halfCubePairWeight_nonneg hε hT) (halfCubePairWeight_sum hε hT) :
        Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent c)).toReal =
    ∑ y, outputWeight (halfCubeMask hε hT).channel (blockPopulationA m T) y *
      (if c * (aggregateBlockSum V y * aggregateBlockSum W y) < 0 then 1 else 0) := by
  have hMeas : MeasurableSet (halfCubeQuadrantEvent c) := by
    unfold halfCubeQuadrantEvent
    exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) =>
      c * (u 0 * u 1)) by fun_prop) measurable_const
  rw [finiteProductProbability_apply _ _ _ _ _ hMeas, ENNReal.toReal_sum]
  · refine Fintype.sum_equiv (assembleBlockPairsEquiv m T) _ _ fun x => ?_
    rw [outputWeight_assembleBlockPairs]
    have hDV : 0 < Real.sqrt (V.card : ℝ) * Real.sqrt 2 :=
      mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hV)) (by positivity)
    have hDW : 0 < Real.sqrt (W.card : ℝ) * Real.sqrt 2 :=
      mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hW)) (by positivity)
    have hIm : 0 < (Real.sqrt (m : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hm))
    let a := (Real.sqrt (m : ℝ))⁻¹ / (Real.sqrt (V.card : ℝ) * Real.sqrt 2)
    let b := (Real.sqrt (m : ℝ))⁻¹ / (Real.sqrt (W.card : ℝ) * Real.sqrt 2)
    have ha : 0 < a := div_pos hIm hDV
    have hb : 0 < b := div_pos hIm hDW
    let Y := (Real.sqrt (m : ℝ))⁻¹ • ∑ i, halfCubeBlockPair V W (x i)
    obtain ⟨h0, h1⟩ := halfCubePairSum_coordinates V W x
    have he : Y ∈ halfCubeQuadrantEvent c ↔
        c * (aggregateBlockSum V (assembleBlockPairsEquiv m T x) *
          aggregateBlockSum W (assembleBlockPairsEquiv m T x)) < 0 := by
      change c * (Y 0 * Y 1) < 0 ↔ _
      rw [h0, h1]
      let v := aggregateBlockSum V (assembleBlockPairsEquiv m T x)
      let w := aggregateBlockSum W (assembleBlockPairsEquiv m T x)
      change c * (a * v * (b * w)) < 0 ↔ c * (v * w) < 0
      rw [show c * (a * v * (b * w)) = (a * b) * (c * (v * w)) by ring]
      simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (mul_pos ha hb) :
        (a * b) * (c * (v * w)) < (a * b) * 0 ↔ _)
    change (if Y ∈ halfCubeQuadrantEvent c then ENNReal.ofReal (∏ i, halfCubePairWeight hε hT (x i))
      else 0).toReal = _
    by_cases h : Y ∈ halfCubeQuadrantEvent c
    · rw [ite_eq_left h, ite_eq_left (he.1 h), mul_one, ENNReal.toReal_ofReal
        (Finset.prod_nonneg fun i _ => halfCubePairWeight_nonneg hε hT (x i))]
      rfl
    · simp only [ite_eq_right h, ite_eq_right (fun hh => h (he.2 hh)), ENNReal.toReal_zero, mul_zero]
  · intro x _
    split <;> simp

end Paper
