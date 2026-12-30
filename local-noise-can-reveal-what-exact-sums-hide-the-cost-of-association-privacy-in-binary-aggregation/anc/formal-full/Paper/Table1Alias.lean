import Paper.Table1BlockLaw
import Paper.LatticeWrapCertificate
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace Paper

variable {T a b m : ℕ}

/-- Probability of declaring population A from a pair of block differences. -/
noncomputable def table1Score (z : ℤ × ℤ) : ℝ :=
  (if z.1*z.2 < 0 then 1 else 0) + (if z.1*z.2 = 0 then 1 else 0)/2

theorem table1Score_mem (z : ℤ × ℤ) : table1Score z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold table1Score
  by_cases h : z.1*z.2 < 0
  · norm_num [h, h.ne, Set.mem_Icc]
  · by_cases hz : z.1*z.2 = 0 <;> norm_num [h, hz, Set.mem_Icc]

private noncomputable def table1RealScore (z : ℝ × ℝ) : ℝ :=
  (if z.1*z.2 < 0 then 1 else 0) + (if z.1*z.2 = 0 then 1 else 0)/2

private theorem table1RealScore_reflect (v w : ℝ) :
    table1RealScore (v, -w) = 1-table1RealScore (v, w) := by
  unfold table1RealScore
  change (if v*(-w) < 0 then (1 : ℝ) else 0) + (if v*(-w) = 0 then 1 else 0)/2 =
    1-((if v*w < 0 then (1 : ℝ) else 0) + (if v*w = 0 then 1 else 0)/2)
  rw [mul_neg]
  obtain h | hz | h := lt_trichotomy (v*w) 0
  · norm_num [h, h.ne, (neg_pos.mpr h).not_gt]
  · norm_num [hz]
  · norm_num [h.ne', h.not_gt, neg_lt_zero.mpr h]

private theorem table1RealScore_scale (z : ℤ × ℤ) :
    table1RealScore (2*(z.1 : ℝ), 2*(z.2 : ℝ)) = table1Score z := by
  have hm : 2*(z.1 : ℝ)*(2*(z.2 : ℝ)) = 4*((z.1*z.2 : ℤ) : ℝ) := by push_cast; ring
  unfold table1RealScore table1Score
  change (if 2*(z.1 : ℝ)*(2*(z.2 : ℝ)) < 0 then (1 : ℝ) else 0) +
    (if 2*(z.1 : ℝ)*(2*(z.2 : ℝ)) = 0 then 1 else 0)/2 = _
  rw [hm]
  have h₁ : 4*((z.1*z.2 : ℤ) : ℝ) < 0 ↔ z.1*z.2 < 0 := by
    calc
      _ ↔ ((z.1*z.2 : ℤ) : ℝ) < 0 := by
        simpa only [mul_zero] using
          (mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 4) :
            4*((z.1*z.2 : ℤ) : ℝ) < 4*0 ↔ _)
      _ ↔ _ := by exact_mod_cast Iff.rfl
  have h₂ : 4*((z.1*z.2 : ℤ) : ℝ) = 0 ↔ z.1*z.2 = 0 := by
    rw [mul_eq_zero, or_iff_right (by norm_num : (4 : ℝ) ≠ 0)]
    exact_mod_cast (Iff.rfl : z.1*z.2 = 0 ↔ z.1*z.2 = 0)
  simp only [h₁, h₂]

noncomputable def table1Accuracy (m : ℕ) (p : Table1BlockCounts a b → ℝ) : ℝ :=
  1/2 + |table1Expect m p table1Score - 1/2|

/-- This is the better orientation of the original test, with random guesses at ties. -/
theorem table1_originalAccuracy_eq (q : MaskLaw T) (f : Fin (T+1) → ℝ)
    (hf : ∀ u, q.density u = f (layerIndex u)) (m : ℕ)
    {V W : Finset (Fin T)} (hd : Disjoint V W) (hc : V ∪ W = univ) :
    let p := releaseMass q.channel (blockPopulationA m T)
    let p' := releaseMass q.channel (blockPopulationB m W)
    let test := halfCubeTieRandomizedTest V W
    max (equalPriorAccuracy p p' test) (equalPriorAccuracy p' p test) =
      table1Accuracy m (table1BlockWeight T V.card W.card f) := by
  classical
  let p := releaseMass q.channel (blockPopulationA m T)
  let p' := releaseMass q.channel (blockPopulationB m W)
  let test : Counts (2*m) T → ℝ := halfCubeTieRandomizedTest V W
  let A := table1Expect m (table1BlockWeight T V.card W.card f) table1Score
  have hscore (y : Matrix (2*m) T) : test (counts y) =
      table1RealScore (aggregateBlockSum V y, aggregateBlockSum W y) := by
    simp [test, halfCubeTieRandomizedTest, table1RealScore, blockOppositeEvent,
      blockTieEvent, aggregateBlockSum_eq_countBlockSignSum]
  have hA : acceptance p test = A := by
    change expect q.channel (blockPopulationA m T) test = A
    rw [expect_eq_sum_outputWeight]
    simp only [hscore]
    rw [table1_populationA_countLaw q f hf m hd hc table1RealScore]
    simp_rw [table1RealScore_scale]
    rfl
  have hB : acceptance p' test = 1-A := by
    change expect q.channel (blockPopulationB m W) test = 1-A
    rw [expect_eq_sum_outputWeight]
    simp only [hscore]
    rw [blockPopulation_reflected_law q m hd table1RealScore]
    simp only [table1RealScore_reflect, mul_sub, mul_one, sum_sub_distrib, outputWeight_sum]
    rw [table1_populationA_countLaw q f hf m hd hc table1RealScore]
    simp_rw [table1RealScore_scale]
    rfl
  have hP : ∑ k, p k = 1 := releaseMass_sum q.channel _
  have hQ : ∑ k, p' k = 1 := releaseMass_sum q.channel _
  have hcompl {w : Counts (2*m) T → ℝ} (hw : ∑ k, w k = 1) :
      acceptance w (fun k => 1-test k) = 1-acceptance w test := by
    simp [acceptance, mul_sub, sum_sub_distrib, hw]
  change max (equalPriorAccuracy p p' test) (equalPriorAccuracy p' p test) = _
  rw [equalPriorAccuracy, equalPriorAccuracy, hcompl hP, hcompl hQ, hA, hB]
  change max ((A+(1-(1-A)))/2) (((1-A)+(1-A))/2) = 1/2 + |A-1/2|
  rw [show (A+(1-(1-A)))/2 = A by ring, show ((1-A)+(1-A))/2=1-A by ring]
  by_cases h : 0 ≤ A-1/2
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (le_of_lt (lt_of_not_ge h)), max_eq_right (by linarith)]
    ring

abbrev Table1Period (P Q : ℕ) := ZMod P × ZMod Q

def table1ResidueMap (P Q : ℕ) : ℤ × ℤ →+ Table1Period P Q where
  toFun z := ((z.1 : ZMod P), (z.2 : ZMod Q))
  map_zero' := by simp
  map_add' x y := by simp

def table1RowResidue (P Q : ℕ) (z : Table1BlockCounts a b) : Table1Period P Q :=
  ((z.1.val : ZMod P), (z.2.val : ZMod Q))

/-- One row's count mass in a rectangular cyclic grid. -/
noncomputable def table1PeriodicRowWeight (P Q : ℕ) (p : Table1BlockCounts a b → ℝ)
    (z : Table1Period P Q) : ℝ :=
  ∑ x, if table1RowResidue P Q x = z then p x else 0

theorem table1PeriodicRowWeight_eq_grid {P Q : ℕ} [NeZero P] [NeZero Q]
    (ha : a < P) (hb : b < Q) (p : Table1BlockCounts a b → ℝ) (z : Table1Period P Q) :
    table1PeriodicRowWeight P Q p z =
      if h : z.1.val ≤ a ∧ z.2.val ≤ b then
        p (⟨z.1.val, Nat.lt_succ_of_le h.1⟩, ⟨z.2.val, Nat.lt_succ_of_le h.2⟩) else 0 := by
  classical
  have hcomp (x : Table1BlockCounts a b) : table1RowResidue P Q x = z ↔
      x.1.val = z.1.val ∧ x.2.val = z.2.val := by
    change ((x.1.val : ZMod P), (x.2.val : ZMod Q)) = z ↔ _
    rw [Prod.ext_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₁' := congrArg ZMod.val h₁
      have h₂' := congrArg ZMod.val h₂
      exact ⟨by simpa only [ZMod.val_natCast_of_lt (by omega : x.1.val < P)] using h₁',
        by simpa only [ZMod.val_natCast_of_lt (by omega : x.2.val < Q)] using h₂'⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by rw [h₁, ZMod.natCast_zmod_val], by rw [h₂, ZMod.natCast_zmod_val]⟩
  unfold table1PeriodicRowWeight
  by_cases hz : z.1.val ≤ a ∧ z.2.val ≤ b
  · rw [dite_eq_left hz]
    let u : Table1BlockCounts a b :=
      (⟨z.1.val, Nat.lt_succ_of_le hz.1⟩, ⟨z.2.val, Nat.lt_succ_of_le hz.2⟩)
    have h (x) : table1RowResidue P Q x = z ↔ x = u := by
      simp only [hcomp, Prod.ext_iff, Fin.ext_iff, u]
    simp [h, u]
  · rw [dite_eq_right hz]
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    intro he
    obtain ⟨h₁, h₂⟩ := (hcomp x).mp he
    exact hz ⟨by omega, by omega⟩

private theorem table1_periodicPair_fiber {P Q : ℕ} (p : Table1BlockCounts a b → ℝ)
    (z : Table1Period P Q × Table1Period P Q) :
    (∑ x : Table1BlockCounts a b × Table1BlockCounts a b,
      if (table1RowResidue P Q x.1, table1RowResidue P Q x.2) = z then
        table1PairWeight p x else 0) =
      table1PeriodicRowWeight P Q p z.1 * table1PeriodicRowWeight P Q p z.2 := by
  exact table1_pair_push_fiber p (table1RowResidue P Q) z

/-- The exact periodically folded experiment has iid row pairs under the pushed row law. -/
theorem table1_periodic_expect_eq_iid_rows {P Q : ℕ} [NeZero P] [NeZero Q]
    (p : Table1BlockCounts a b → ℝ) (m : ℕ) (g : Table1Period P Q → ℝ) :
    table1Expect m p (fun z => g (table1ResidueMap P Q z)) =
      ∑ x : Fin m → Table1Period P Q × Table1Period P Q,
          (∏ i, table1PeriodicRowWeight P Q p (x i).1 * table1PeriodicRowWeight P Q p (x i).2) *
            g (∑ i, ((x i).1 - (x i).2)) := by
  classical
  let φ (x : Table1BlockCounts a b × Table1BlockCounts a b) :=
    (table1RowResidue P Q x.1, table1RowResidue P Q x.2)
  have h (x : Table1BlockCounts a b × Table1BlockCounts a b) :
      table1ResidueMap P Q (table1PairDifference x) = (φ x).1 - (φ x).2 := by
    simp [table1ResidueMap, table1PairDifference, table1RowResidue, φ]
  simp only [table1Expect, table1TotalDifference, map_sum, h]
  rw [table1_iid_sum_push (table1PairWeight p) φ (fun x => g (∑ i, ((x i).1 - (x i).2)))]
  simp_rw [φ, table1_periodicPair_fiber p]

noncomputable def table1PeriodicScore {P Q : ℕ} (z : Table1Period P Q) : ℝ :=
  table1Score (centeredResidue (P : ℤ) z.1.val, centeredResidue (Q : ℤ) z.2.val)

noncomputable def table1PeriodicAccuracy (P Q m : ℕ) (p : Table1BlockCounts a b → ℝ) : ℝ :=
  1/2 + |table1Expect m p (fun z => table1PeriodicScore (table1ResidueMap P Q z)) - 1/2|

private theorem table1_centered_cast {P : ℕ} [NeZero P] (z : ℤ) :
    centeredResidue (P : ℤ) ((z : ZMod P).val : ℤ) = centeredResidue (P : ℤ) z := by
  rw [ZMod.val_intCast]
  simp [centeredResidue, Int.add_emod]

private theorem table1_centered_eq_in_radius {P H : ℕ} [NeZero P] (hp : 2*H ≤ P)
    {z : ℤ} (hz : |z| < (H : ℤ)) :
    centeredResidue (P : ℤ) ((z : ZMod P).val : ℤ) = z := by
  rw [table1_centered_cast]
  apply centeredResidue_eq_of_mem
  have h := abs_lt.mp hz
  change -( (P : ℤ)/2) ≤ z ∧ z < (P : ℤ)-(P : ℤ)/2
  omega

def table1AxisDifference (c : Table1BlockCounts a b → ℕ)
    (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) : ℤ :=
  ∑ i, ((c (x i).1 : ℤ) - (c (x i).2 : ℤ))

noncomputable def table1AxisMoment (p : Table1BlockCounts a b → ℝ)
    (c : Table1BlockCounts a b → ℕ) (r : ℝ) : ℝ := ∑ u, p u * r^(c u)

noncomputable def table1ChernoffBound (p : Table1BlockCounts a b → ℝ)
    (c : Table1BlockCounts a b → ℕ) (r : ℝ) (m H : ℕ) : ℝ :=
  2*(table1AxisMoment p c r * table1AxisMoment p c r⁻¹)^m / r^H

private theorem table1_axisExp_mgf (p : Table1BlockCounts a b → ℝ)
    (c : Table1BlockCounts a b → ℕ) (m : ℕ) (t : ℝ) :
    (∑ x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b,
      (∏ i, table1PairWeight p (x i)) * Real.exp (t*(table1AxisDifference c x : ℝ))) =
    ((∑ u, p u * Real.exp (t*c u)) * (∑ u, p u * Real.exp (-t*c u)))^m := by
  let F (z : Table1BlockCounts a b × Table1BlockCounts a b) :=
    (p z.1 * Real.exp (t*c z.1)) * (p z.2 * Real.exp (-t*c z.2))
  have hx (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) :
      Real.exp (t*(table1AxisDifference c x : ℝ)) =
        ∏ i, Real.exp (t*c (x i).1) * Real.exp (-t*c (x i).2) := by
    rw [table1AxisDifference, Int.cast_sum, mul_sum, Real.exp_sum]
    apply prod_congr rfl
    intro i _
    push_cast
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = ∑ x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b, ∏ i, F (x i) := by
      apply sum_congr rfl
      intro x _
      rw [hx, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      unfold F table1PairWeight
      ring
    _ = ∏ _ : Fin m, ∑ z, F z := (Fintype.prod_sum (fun (_ : Fin m) z => F z)).symm
    _ = _ := by
      have hF : (∑ z, F z) = (∑ u, p u * Real.exp (t*c u)) *
          (∑ u, p u * Real.exp (-t*c u)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp [hF]

/-- Two-sided Chernoff bound for one axis of the paired difference. -/
theorem table1_axisChernoff (p : Table1BlockCounts a b → ℝ) (hp : ∀ z, 0 ≤ p z)
    (c : Table1BlockCounts a b → ℕ) (m H : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (∑ x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b,
      if (H : ℤ) ≤ |table1AxisDifference c x| then ∏ i, table1PairWeight p (x i) else 0)
      ≤ table1ChernoffBound p c r m H := by
  classical
  let w (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) := ∏ i, table1PairWeight p (x i)
  have hw (x) : 0 ≤ w x := prod_nonneg fun i _ => mul_nonneg (hp _) (hp _)
  have hPos : 0 < r := zero_lt_one.trans_le hr
  have ht := Real.log_nonneg hr
  have hexp (k : ℕ) : Real.exp (Real.log r * k) = r^k := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hPos]
  have hexp' (k : ℕ) : Real.exp (-(Real.log r) * k) = (r⁻¹)^k := by
    rw [neg_mul, Real.exp_neg, hexp, inv_pow]
  have hcast (z : ℤ) : (H : ℝ) ≤ |(z : ℝ)| ↔ (H : ℤ) ≤ |z| := by exact_mod_cast Iff.rfl
  have h := finite_exponential_abs_tail_bound w (fun x => (table1AxisDifference c x : ℝ))
    hw (H : ℝ) ht
  simp only [hcast] at h
  change _ ≤ _
  have hM := table1_axisExp_mgf p c m (Real.log r)
  have hM' := table1_axisExp_mgf p c m (-(Real.log r))
  simp only [hexp, hexp', neg_neg] at hM hM'
  dsimp only [w] at h
  rw [hM, hM', hexp', inv_pow] at h
  unfold table1ChernoffBound table1AxisMoment
  rw [mul_comm (∑ u, p u * (r⁻¹)^(c u))] at h
  exact h.trans_eq (by ring)

theorem table1_periodicAccuracy_error {P Q : ℕ} [NeZero P] [NeZero Q]
    (p : Table1BlockCounts a b → ℝ) (hp : ∀ z, 0 ≤ p z) (m H : ℕ)
    (hP : 2*H ≤ P) (hQ : 2*H ≤ Q) {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    |table1Accuracy m p - table1PeriodicAccuracy P Q m p| ≤
      table1ChernoffBound p (fun z => z.1.val) r₁ m H +
      table1ChernoffBound p (fun z => z.2.val) r₂ m H := by
  classical
  let w (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) := ∏ i, table1PairWeight p (x i)
  let bad₁ (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) :=
    (H : ℤ) ≤ |(table1TotalDifference x).1|
  let bad₂ (x : Fin m → Table1BlockCounts a b × Table1BlockCounts a b) :=
    (H : ℤ) ≤ |(table1TotalDifference x).2|
  have hw (x) : 0 ≤ w x := prod_nonneg fun i _ => mul_nonneg (hp _) (hp _)
  have hgood (x) (hx : ¬(bad₁ x ∨ bad₂ x)) :
      table1Score (table1TotalDifference x) =
        table1PeriodicScore (table1ResidueMap P Q (table1TotalDifference x)) := by
    unfold table1PeriodicScore
    change _ = table1Score
      (centeredResidue (P : ℤ) (((table1TotalDifference x).1 : ZMod P).val : ℤ),
       centeredResidue (Q : ℤ) (((table1TotalDifference x).2 : ZMod Q).val : ℤ))
    rw [table1_centered_eq_in_radius hP (lt_of_not_ge (fun h => hx (Or.inl h))),
      table1_centered_eq_in_radius hQ (lt_of_not_ge (fun h => hx (Or.inr h)))]
  have h := finite_bounded_score_alias_error w (fun x => table1Score (table1TotalDifference x))
    (fun x => table1PeriodicScore (table1ResidueMap P Q (table1TotalDifference x)))
    hw (fun x => bad₁ x ∨ bad₂ x) (fun _ => table1Score_mem _)
    (fun _ => table1Score_mem _) hgood
  have hu : (∑ x, if bad₁ x ∨ bad₂ x then w x else 0) ≤
      (∑ x, if bad₁ x then w x else 0) + ∑ x, if bad₂ x then w x else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h₁ : bad₁ x <;> by_cases h₂ : bad₂ x <;> simp [h₁, h₂, hw x]
  have h₁ : (∑ x, if bad₁ x then w x else 0) ≤ table1ChernoffBound p (fun z => z.1.val) r₁ m H := by
    simpa only [bad₁, table1TotalDifference, Prod.fst_sum, table1PairDifference, table1AxisDifference, w]
      using table1_axisChernoff p hp (fun z => z.1.val) m H hr₁
  have h₂ : (∑ x, if bad₂ x then w x else 0) ≤ table1ChernoffBound p (fun z => z.2.val) r₂ m H := by
    simpa only [bad₂, table1TotalDifference, Prod.snd_sum, table1PairDifference, table1AxisDifference, w]
      using table1_axisChernoff p hp (fun z => z.2.val) m H hr₂
  refine (le_trans ?_ (h.trans (hu.trans (add_le_add h₁ h₂))))
  unfold table1Accuracy table1PeriodicAccuracy
  rw [add_sub_add_left_eq_sub]
  let a := table1Expect m p table1Score
  let b := table1Expect m p (fun z => table1PeriodicScore (table1ResidueMap P Q z))
  change abs (abs (a-1/2) - abs (b-1/2)) ≤ abs (a-b)
  simpa only [show a-1/2-(b-1/2)=a-b by ring] using
    abs_abs_sub_abs_le_abs_sub (a-1/2) (b-1/2)

end Paper
