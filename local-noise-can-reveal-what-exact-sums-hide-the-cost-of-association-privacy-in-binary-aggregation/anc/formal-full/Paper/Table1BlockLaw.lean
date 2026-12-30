import Paper.HalfCubePairsExperiment
import Paper.HalfCubeTable
import Paper.LayerLaw

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace Paper

variable {T m : ℕ}

/-- The possible numbers of positive bits in the two blocks. -/
abbrev Table1BlockCounts (a b : ℕ) := Fin (a+1) × Fin (b+1)

private def positiveIn (V : Finset (Fin T)) (u : Row T) : Finset (Fin T) :=
  V.filter (fun t => u t = true)

def table1BlockCount (V : Finset (Fin T)) (u : Row T) : Fin (V.card+1) :=
  ⟨(positiveIn V u).card, Nat.lt_succ_of_le (card_filter_le _ _)⟩

def table1CountPair (V W : Finset (Fin T)) (u : Row T) : Table1BlockCounts V.card W.card :=
  (table1BlockCount V u, table1BlockCount W u)

/-- A layer density determines the two block-count masses on every row. -/
noncomputable def table1BlockWeight (T a b : ℕ) (f : Fin (T+1) → ℝ) :
    Table1BlockCounts a b → ℝ := fun z =>
  ((a.choose z.1.val : ℝ) * (b.choose z.2.val : ℝ)) *
    f ⟨T-(z.1.val+z.2.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ / (2 : ℝ)^T

private theorem partition_pos_layer {V W : Finset (Fin T)} (hDisj : Disjoint V W)
    (hCover : V ∪ W = univ) (u : Row T) :
    (layerIndex u).val = T - ((table1BlockCount V u).val + (table1BlockCount W u).val) := by
  have hPos : positiveIn V u ∪ positiveIn W u = positiveIn univ u := by
    rw [← hCover]
    exact (filter_union _ _ _).symm
  have hd : Disjoint (positiveIn V u) (positiveIn W u) :=
    hDisj.mono (filter_subset _ _) (filter_subset _ _)
  have hNeg : negativeCoordinates u = univ \ positiveIn univ u := by
    ext t
    cases hu : u t <;> simp [positiveIn, negativeCoordinates, hu]
  change (negativeCoordinates u).card =
    T - ((positiveIn V u).card + (positiveIn W u).card)
  rw [hNeg, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    ← hPos, card_union_of_disjoint hd]

private theorem table1_count_fiber_card {V W : Finset (Fin T)} (hDisj : Disjoint V W)
    (hCover : V ∪ W = univ) (z : Table1BlockCounts V.card W.card) :
    Fintype.card {u : Row T // table1CountPair V W u = z} =
      V.card.choose z.1.val * W.card.choose z.2.val := by
  classical
  let s := (V.powersetCard z.1.val) ×ˢ (W.powersetCard z.2.val)
  let rowFrom (p : ↑s) : Row T := fun t => decide (t ∈ p.1.1 ∨ t ∈ p.1.2)
  have has (p : ↑s) : p.1.1 ⊆ V ∧ p.1.1.card = z.1.val ∧
      p.1.2 ⊆ W ∧ p.1.2.card = z.2.val := by
    have h := mem_product.mp p.2
    exact ⟨(mem_powersetCard.mp h.1).1, (mem_powersetCard.mp h.1).2,
      (mem_powersetCard.mp h.2).1, (mem_powersetCard.mp h.2).2⟩
  have hv (p : ↑s) : positiveIn V (rowFrom p) = p.1.1 := by
    ext t
    simp only [positiveIn, mem_filter, rowFrom, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, h | h⟩
      · exact h
      · exact False.elim ((disjoint_left.mp hDisj) ht ((has p).2.2.1 h))
    · exact fun ht => ⟨(has p).1 ht, Or.inl ht⟩
  have hw (p : ↑s) : positiveIn W (rowFrom p) = p.1.2 := by
    ext t
    simp only [positiveIn, mem_filter, rowFrom, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, h | h⟩
      · exact False.elim ((disjoint_left.mp hDisj) ((has p).1 h) ht)
      · exact h
    · exact fun ht => ⟨(has p).2.2.1 ht, Or.inr ht⟩
  let toPair (u : {u : Row T // table1CountPair V W u = z}) : ↑s :=
    ⟨(positiveIn V u.1, positiveIn W u.1), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset _ _, congrArg (fun x => x.1.val) u.2⟩,
        mem_powersetCard.mpr ⟨filter_subset _ _, congrArg (fun x => x.2.val) u.2⟩⟩⟩
  let ofPair (p : ↑s) : {u : Row T // table1CountPair V W u = z} :=
    ⟨rowFrom p, by
      apply Prod.ext <;> apply Fin.ext
      · change (positiveIn V (rowFrom p)).card = _
        rw [hv, (has p).2.1]
      · change (positiveIn W (rowFrom p)).card = _
        rw [hw, (has p).2.2.2]⟩
  let e : {u : Row T // table1CountPair V W u = z} ≃ ↑s :=
    { toFun := toPair
      invFun := ofPair
      left_inv := by
        intro u
        apply Subtype.ext
        funext t
        change decide ((t ∈ positiveIn V u.1) ∨ t ∈ positiveIn W u.1) = u.1 t
        have ht : t ∈ V ∨ t ∈ W := by
          simpa only [← mem_union, hCover] using (mem_univ t : t ∈ (univ : Finset (Fin T)))
        cases h : u.1 t
        · simp [positiveIn, h]
        · simp [positiveIn, h, ht]
      right_inv := by
        intro p
        apply Subtype.ext
        exact Prod.ext (hv p) (hw p) }
  simpa only [s, Fintype.card_coe, card_product, card_powersetCard] using Fintype.card_congr e

theorem table1BlockWeight_eq_fiber (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u))
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ)
    (z : Table1BlockCounts V.card W.card) :
    (∑ u, if table1CountPair V W u = z then q.weight u else 0) =
      table1BlockWeight T V.card W.card f z := by
  classical
  let k : Fin (T+1) := ⟨T-(z.1.val+z.2.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have hq (u : Row T) : q.weight u = f (layerIndex u) / (2 : ℝ)^T := by
    have h := hf u
    simp only [MaskLaw.density, cube_card, Nat.cast_pow, Nat.cast_ofNat] at h
    exact (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact h)
  have hconst (u : Row T) (hu : table1CountPair V W u = z) :
      q.weight u = f k / (2 : ℝ)^T := by
    rw [hq]
    have hk : layerIndex u = k := by
      apply Fin.ext
      rw [partition_pos_layer hd hc]
      change T-((table1CountPair V W u).1.val + (table1CountPair V W u).2.val) = _
      rw [hu]
    rw [hk]
  rw [← sum_filter]
  calc
    _ = ∑ u ∈ univ.filter (fun u => table1CountPair V W u = z), f k / (2 : ℝ)^T :=
      sum_congr rfl fun u hu => hconst u (mem_filter.mp hu).2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      rw [← Fintype.card_subtype, table1_count_fiber_card hd hc]
      simp only [table1BlockWeight, Nat.cast_mul, mul_div_assoc]
      rfl

theorem table1BlockWeight_nonneg (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u))
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ)
    (z : Table1BlockCounts V.card W.card) :
    0 ≤ table1BlockWeight T V.card W.card f z := by
  rw [← table1BlockWeight_eq_fiber q f hf hd hc]
  exact sum_nonneg fun u _ => by split <;> first | exact q.nonneg u | exact le_rfl

theorem table1BlockWeight_sum (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u))
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ) :
    ∑ z, table1BlockWeight T V.card W.card f z = 1 := by
  classical
  simp_rw [← table1BlockWeight_eq_fiber q f hf hd hc]
  rw [sum_comm]
  simpa using q.mass

theorem blockSignSum_eq_table1BlockCount (V : Finset (Fin T)) (u : Row T) :
    blockSignSum V u = 2 * ((table1BlockCount V u).val : ℝ) - (V.card : ℝ) := by
  have h (t : Fin T) : sign (u t) = 2 * (if u t = true then (1 : ℝ) else 0) - 1 := by
    cases hu : u t <;> norm_num [sign, hu]
  unfold blockSignSum
  simp only [h, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem table1_finite_sum_push {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (φ : A → B) (g : B → ℝ) :
    (∑ x, p x * g (φ x)) = ∑ z, (∑ x, if φ x = z then p x else 0) * g z := by
  classical
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem table1_iid_sum_push {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (φ : A → B) (g : (Fin m → B) → ℝ) :
    (∑ x : Fin m → A, (∏ i, p (x i)) * g (fun i => φ (x i))) =
      ∑ z : Fin m → B, (∏ i, ∑ x, if φ x = z i then p x else 0) * g z := by
  classical
  apply (table1_finite_sum_push (fun x : Fin m → A => ∏ i, p (x i))
    (fun x i => φ (x i)) g).trans
  apply sum_congr rfl
  intro z _
  congr 1
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : (fun i => φ (x i)) = z
  · rw [ite_eq_left h]
    apply prod_congr rfl
    intro i _
    exact (ite_eq_left (congrFun h i)).symm
  · obtain ⟨i, hi⟩ : ∃ i, φ (x i) ≠ z i := by
      by_contra h'
      exact h (funext fun i => by
        by_contra hi
        exact h' ⟨i, hi⟩)
    rw [ite_eq_right h]
    symm
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

noncomputable def table1PairWeight {a b : ℕ} (p : Table1BlockCounts a b → ℝ)
    (x : Table1BlockCounts a b × Table1BlockCounts a b) : ℝ := p x.1 * p x.2

def table1PairDifference {a b : ℕ} (x : Table1BlockCounts a b × Table1BlockCounts a b) : ℤ × ℤ :=
  ((x.1.1.val : ℤ) - x.2.1.val, (x.1.2.val : ℤ) - x.2.2.val)

def table1TotalDifference {a b : ℕ} (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) :
    ℤ × ℤ := ∑ i, table1PairDifference (x i)

noncomputable def table1Expect {a b : ℕ} (m : ℕ) (p : Table1BlockCounts a b → ℝ)
    (g : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b,
    (∏ i, table1PairWeight p (x i)) * g (table1TotalDifference x)

theorem table1_pair_push_fiber {A B : Type*} [Fintype A] [DecidableEq B]
    (p : A → ℝ) (φ : A → B) (z : B × B) :
    (∑ x : A × A, if (φ x.1, φ x.2) = z then p x.1 * p x.2 else 0) =
      (∑ u, if φ u = z.1 then p u else 0) * ∑ v, if φ v = z.2 then p v else 0 := by
  classical
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases hu : φ u = z.1 <;> by_cases hv : φ v = z.2 <;> simp [Prod.ext_iff, hu, hv]

private theorem table1_assembled_signSum (V : Finset (Fin T)) (x : Fin m → Row T × Row T) :
    aggregateBlockSum V (assembleBlockPairsEquiv m T x) =
      2 * (((∑ i : Fin m, (((table1BlockCount V (x i).1).val : ℤ) -
      (table1BlockCount V (x i).2).val)) : ℤ) : ℝ) := by
  rw [aggregateBlockSum_assembleBlockPairs, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [blockSignSum_eq_table1BlockCount, Int.cast_sub, Int.cast_natCast]
  ring

theorem table1_populationA_countLaw (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u))
    (m : ℕ) {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ)
    (g : ℝ × ℝ → ℝ) :
    (∑ y, outputWeight q.channel (blockPopulationA m T) y *
      g (aggregateBlockSum V y, aggregateBlockSum W y)) =
      table1Expect m (table1BlockWeight T V.card W.card f)
        (fun z => g (2*(z.1 : ℝ), 2*(z.2 : ℝ))) := by
  classical
  let φ := table1CountPair V W
  let p := table1BlockWeight T V.card W.card f
  let gg (x : Fin m → Table1BlockCounts V.card W.card × Table1BlockCounts V.card W.card) :=
    g (2*((table1TotalDifference x).1 : ℝ), 2*((table1TotalDifference x).2 : ℝ))
  let ψ (x : Row T × Row T) := (φ x.1, φ x.2)
  calc
    _ = ∑ x : Fin m → Row T × Row T, (∏ i, q.weight (x i).1 * q.weight (x i).2) *
        gg (fun i => ψ (x i)) := by
      symm
      refine Fintype.sum_equiv (assembleBlockPairsEquiv m T) _ _ fun x => ?_
      rw [outputWeight_assembleBlockPairs, table1_assembled_signSum, table1_assembled_signSum]
      simp only [gg, table1TotalDifference, Prod.fst_sum, Prod.snd_sum,
        table1PairDifference, ψ, φ, table1CountPair]
    _ = _ := by
      change _ = ∑ x, (∏ i, table1PairWeight p (x i)) * gg x
      rw [table1_iid_sum_push (fun x : Row T × Row T => q.weight x.1 * q.weight x.2) ψ gg]
      simp only [ψ, φ]
      simp_rw [table1_pair_push_fiber, table1BlockWeight_eq_fiber q f hf hd hc]
      rfl

end Paper
