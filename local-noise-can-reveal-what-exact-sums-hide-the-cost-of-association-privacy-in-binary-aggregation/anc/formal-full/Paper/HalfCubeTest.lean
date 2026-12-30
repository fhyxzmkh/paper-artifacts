import Paper.HalfCube
import Paper.Intro
import Paper.ScalarRisk.Count

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

def blockPopulationA (m T : ℕ) : Matrix (2 * m) T :=
  fun i _ => decide (i.val < m)

def reflectColumns (W : Finset (Fin T)) (x : Matrix n T) : Matrix n T :=
  fun i t => if t ∈ W then !(x i t) else x i t

def blockPopulationB (m : ℕ) (W : Finset (Fin T)) : Matrix (2 * m) T :=
  reflectColumns W (blockPopulationA m T)

theorem reflectColumns_involutive (W : Finset (Fin T)) :
    Function.Involutive (@reflectColumns n T W) := by
  intro x
  funext i t
  by_cases h : t ∈ W <;> simp [reflectColumns, h]

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

theorem blockPopulationA_countPos (m : ℕ) (t : Fin T) : countPos (blockPopulationA m T) t = m := by
  let r : Fin (2 * m + 1) := ⟨m, by omega⟩
  exact congrArg Fin.val (ScalarRisk.bitCount_representative r)

theorem signSums_reflectColumns (W : Finset (Fin T)) (x : Matrix n T) (t : Fin T) :
    signSums (reflectColumns W x) t = if t ∈ W then -signSums x t else signSums x t := by
  by_cases hw : t ∈ W
  · simp only [hw, ite_true, signSums, reflectColumns]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i t <;> norm_num
  · simp [hw, signSums, reflectColumns]

theorem blockPopulation_sameCounts (m : ℕ) (W : Finset (Fin T)) :
    counts (blockPopulationA m T) = counts (blockPopulationB m W) := by
  apply (signSums_eq_iff_counts_eq _ _).1
  have hzero (t : Fin T) : signSums (blockPopulationA m T) t = 0 := by
    rw [signSums_eq_countPos, blockPopulationA_countPos]
    push_cast
    ring
  funext t
  simp [blockPopulationB, signSums_reflectColumns, hzero]

theorem outputWeight_reflectColumns (q : MaskLaw T) (W : Finset (Fin T)) (x y : Matrix n T) :
    outputWeight q.channel (reflectColumns W x) (reflectColumns W y) = outputWeight q.channel x y := by
  unfold outputWeight
  apply Finset.prod_congr rfl
  intro i _
  have h : maskWith (reflectColumns W x i) (reflectColumns W y i) = maskWith (x i) (y i) := by
    funext t
    by_cases hw : t ∈ W
    · cases x i t <;> cases y i t <;> simp [reflectColumns, hw, maskWith]
    · simp [reflectColumns, hw, maskWith]
  change q.weight (maskWith (reflectColumns W x i) (reflectColumns W y i)) =
      q.weight (maskWith (x i) (y i))
  rw [h]

noncomputable def aggregateBlockSum (V : Finset (Fin T)) (y : Matrix n T) : ℝ :=
  ∑ i, blockSignSum V (y i)

theorem aggregateBlockSum_reflect_disjoint {V W : Finset (Fin T)} (hVW : Disjoint V W)
    (y : Matrix n T) :
    aggregateBlockSum V (reflectColumns W y) = aggregateBlockSum V y := by
  unfold aggregateBlockSum blockSignSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t ht
  have hnot : t ∉ W := fun hw => Finset.disjoint_left.1 hVW ht hw
  simp [reflectColumns, hnot]

theorem aggregateBlockSum_reflect (W : Finset (Fin T)) (y : Matrix n T) :
    aggregateBlockSum W (reflectColumns W y) = -aggregateBlockSum W y := by
  unfold aggregateBlockSum blockSignSum
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t ht
  simp [reflectColumns, ht, sign_not]

theorem blockPopulation_reflected_law (q : MaskLaw T) (m : ℕ) {V W : Finset (Fin T)}
    (hVW : Disjoint V W) (f : ℝ × ℝ → ℝ) :
    (∑ y, outputWeight q.channel (blockPopulationB m W) y *
      f (aggregateBlockSum V y, aggregateBlockSum W y)) =
    ∑ y, outputWeight q.channel (blockPopulationA m T) y *
      f (aggregateBlockSum V y, -aggregateBlockSum W y) := by
  symm
  refine Fintype.sum_equiv (reflectColumns_involutive W).toPerm _ _ (fun y => ?_)
  change outputWeight q.channel (blockPopulationA m T) y *
    f (aggregateBlockSum V y, -aggregateBlockSum W y) =
      outputWeight q.channel (reflectColumns W (blockPopulationA m T)) (reflectColumns W y) *
        f (aggregateBlockSum V (reflectColumns W y), aggregateBlockSum W (reflectColumns W y))
  rw [outputWeight_reflectColumns, aggregateBlockSum_reflect_disjoint hVW, aggregateBlockSum_reflect]

noncomputable def countBlockSignSum (V : Finset (Fin T)) (k : Counts n T) : ℝ :=
  ∑ t ∈ V, (signOfCounts k t : ℝ)

theorem aggregateBlockSum_eq_countBlockSignSum (V : Finset (Fin T)) (y : Matrix n T) :
    aggregateBlockSum V y = countBlockSignSum V (counts y) := by
  unfold aggregateBlockSum blockSignSum countBlockSignSum
  rw [signOfCounts_counts]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold signSums
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i t = true <;> simp [sign, h]

noncomputable def blockOppositeEvent (V W : Finset (Fin T)) (k : Counts n T) : ℝ :=
  open scoped Classical in if countBlockSignSum V k * countBlockSignSum W k < 0 then 1 else 0

theorem blockOppositeEvent_advantage_le_D (Q : Channel T) (m : ℕ) (V W : Finset (Fin T)) :
    acceptance (releaseMass Q (blockPopulationA m T)) (blockOppositeEvent V W) -
      acceptance (releaseMass Q (blockPopulationB m W)) (blockOppositeEvent V W) ≤ D Q (2 * m) := by
  apply (acceptance_sub_le_TV _ _ _ ((releaseMass_sum Q _).trans (releaseMass_sum Q _).symm) ?_).trans
  · exact (D_le_iff Q (2 * m) (D Q (2 * m))).1 le_rfl _ _ (blockPopulation_sameCounts m W)
  · intro k
    unfold blockOppositeEvent
    split <;> norm_num [Set.mem_Icc]

end Paper
