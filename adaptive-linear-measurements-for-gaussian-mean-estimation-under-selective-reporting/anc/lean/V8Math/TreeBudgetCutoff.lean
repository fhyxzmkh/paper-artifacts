import V8Math.TreeDepthSchedule

open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section

/-- The accepted prefix stops before the first batch exceeding the remaining budget. -/
def treeCappedBatches : ℕ → List ℕ → List ℕ
  | _, [] => []
  | remaining, q::qs =>
      if q ≤ remaining then q::treeCappedBatches (remaining-q) qs else []

theorem treeCappedBatches_sum (budget : ℕ) (costs : List ℕ) :
    (treeCappedBatches budget costs).sum ≤ budget := by
  induction costs generalizing budget with
  | nil => simp [treeCappedBatches]
  | cons q qs ih =>
    by_cases hq : q ≤ budget
    · rw [treeCappedBatches,ite_eq_left hq,List.sum_cons]
      have h := ih (budget-q)
      omega
    · simp [treeCappedBatches,hq]

theorem treeCappedBatches_cutoff (budget : ℕ) (costs : List ℕ) :
    ∃ unused, treeCappedBatches budget costs ++ unused = costs ∧
      ∀ q qs, unused = q::qs → budget < (treeCappedBatches budget costs).sum+q := by
  induction costs generalizing budget with
  | nil =>
    refine ⟨[],by simp [treeCappedBatches],?_⟩
    intro _ _ h
    cases h
  | cons q qs ih =>
    by_cases hq : q ≤ budget
    · obtain ⟨unused,he,hu⟩ := ih (budget-q)
      refine ⟨unused,?_,?_⟩
      · rw [treeCappedBatches,ite_eq_left hq,List.cons_append,he]
      · intro p ps hhead
        have h := hu p ps hhead
        rw [treeCappedBatches,ite_eq_left hq,List.sum_cons]
        omega
    · refine ⟨q::qs,by simp [treeCappedBatches,hq],?_⟩
      intro p ps he
      cases he
      simpa [treeCappedBatches,hq] using (lt_of_not_ge hq)

theorem treeCappedBatches_length (budget : ℕ) (costs : List ℕ) :
    (treeCappedBatches budget costs).length ≤ costs.length := by
  obtain ⟨unused,he,_⟩ := treeCappedBatches_cutoff budget costs
  have h := congrArg List.length he
  rw [List.length_append] at h
  omega

theorem treeCappedBatches_eq_iff (budget : ℕ) (costs : List ℕ) :
    treeCappedBatches budget costs = costs ↔ costs.sum ≤ budget := by
  constructor
  · intro h
    exact h ▸ treeCappedBatches_sum budget costs
  · intro h
    induction costs generalizing budget with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.sum_cons] at h
      have hq : q ≤ budget := by omega
      have hs : qs.sum ≤ budget-q := by omega
      rw [treeCappedBatches,ite_eq_left hq,ih (budget-q) hs]

/-- The first batch pays for the pilot, one query per complete block, and the remainder. -/
def treeQueryLimit (n a : ℕ) : ℕ := 1+2^a+6*⌈(n:ℝ)/(2^a:ℕ)⌉₊

theorem treeFirstBatch_fits (n a : ℕ) :
    1+n/(2^a)+n%(2^a) ≤ treeQueryLimit n a := by
  let b : ℕ := 2^a
  have hb : 0 < b := by unfold b; positivity
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq : ((n/b:ℕ):ℝ) ≤ (n:ℝ)/b := by
    rw [le_div_iff₀ hbR]
    exact_mod_cast Nat.div_mul_le_self n b
  have hc : n/b ≤ ⌈(n:ℝ)/b⌉₊ := by exact_mod_cast (hq.trans (Nat.le_ceil _))
  have hm := Nat.mod_lt n hb
  change 1+n/b+n%b ≤ 1+b+6*⌈(n:ℝ)/b⌉₊
  omega

theorem treeQueryLimit_bound {n a : ℕ} (hN : (2:ℕ)^a*2^a ≤ n) :
    (treeQueryLimit n a:ℝ) ≤ 14*((n:ℝ)/(2^a:ℕ)) := by
  let b : ℕ := 2^a
  let x : ℝ := n/(b:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hb
  have hx : (b:ℝ) ≤ x := (le_div_iff₀ hbR).mpr (by exact_mod_cast hN)
  have hx0 : 0 ≤ x := by positivity
  have hc : (⌈x⌉₊:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx0).le
  change ((1+b+6*⌈x⌉₊:ℕ):ℝ) ≤ 14*x
  push_cast
  linarith only [hx,hb1,hc]

theorem treeQueryLimit_scaled {t D : ℝ} {n : ℕ} (l : ℕ) (ht : 1 ≤ t) (hD : 0 < D)
    (hN : (2:ℕ)^treeInitialPower l t D*2^treeInitialPower l t D ≤ n) :
    (treeQueryLimit n (treeInitialPower l t D):ℝ) ≤ 28*D*n/roundWeight l t := by
  let b : ℕ := 2^treeInitialPower l t D
  let w := roundWeight l t
  have hb : 0 < (b:ℝ) := by unfold b; positivity
  have hw : 0 < w := zero_lt_one.trans_le (roundWeight_one l ht)
  have he : w ≤ 2*(b:ℝ)*D := (div_le_iff₀ hD).mp
    (by simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using (treeInitialPower_size_lower l t D).le)
  have hd : (n:ℝ)/b ≤ (2*D*n)/w := by
    rw [div_le_div_iff₀ hb hw]
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq
    ring
  calc
    _ ≤ 14*((n:ℝ)/b) := treeQueryLimit_bound hN
    _ ≤ 14*((2*D*n)/w) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring

end
end V8.RealModel
