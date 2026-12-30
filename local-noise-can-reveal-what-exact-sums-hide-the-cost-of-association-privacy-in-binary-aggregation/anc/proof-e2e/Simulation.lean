import Paper.Intro
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section
namespace Preprint
open Paper
variable {T n : ℕ}

def uniformError (Q : Channel T) (K : ReleaseSimulator n T) : ℝ :=
  ⨆ x : Matrix n T, TV (releaseMass Q x) (K.mass (counts x))

def bestSimulation (Q : Channel T) (n : ℕ) : ℝ :=
  ⨅ K : ReleaseSimulator n T, uniformError Q K

theorem simulation (Q : Channel T) (n : ℕ) :
    D Q n / 2 ≤ bestSimulation Q n ∧ bestSimulation Q n ≤ D Q n := by
  let K := representativeSimulator Q n
  let _ : Nonempty (ReleaseSimulator n T) := ⟨K⟩
  have low (p : ReleaseSimulator n T) : D Q n / 2 ≤ uniformError Q p := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
    rw [mul_comm]
    apply D_le_twice_of_simulator Q p
    intro x
    exact le_ciSup (f := fun z => TV (releaseMass Q z) (p.mass (counts z))) (Set.finite_range _).bddAbove x
  refine ⟨le_ciInf low, (ciInf_le ?_ K).trans ?_⟩
  · exact ⟨D Q n / 2, Set.forall_mem_range.mpr low⟩
  · exact ciSup_le (representativeSimulator_error Q _ le_rfl)

/-- No modular collision on the full sign-sum interval, including negative sums. -/
theorem signEmbedding (x y : Matrix n T) :
    (fun i => (signSums x i : ZMod (2*n+1))) =
    (fun i => (signSums y i : ZMod (2*n+1))) ↔ counts x = counts y := by
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simp only [signSums_eq_countPos, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, sub_left_inj] at e
    have e' : ((2 * countPos x i : ℕ) : ZMod (2*n+1)) =
        ((2 * countPos y i : ℕ) : ZMod (2*n+1)) := by push_cast; exact e
    have a := countPos_le x i
    have b := countPos_le y i
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp e'
    have := Nat.ModEq.eq_of_lt_of_lt eq (by omega) (by omega)
    apply Fin.ext
    simp only [counts_val]
    omega
  · intro h
    funext i
    simp only [signSums_eq_countPos, ← counts_val, h]

theorem privateReportVector {Q : Channel T} {ε : ℝ} (hp : PureLDP Q ε)
    {x x' : Matrix n T} (i : Fin n) (hs : ∀ j, j ≠ i → x j = x' j) (y : Matrix n T) :
    outputWeight Q x y ≤ Real.exp ε * outputWeight Q x' y := by
  classical
  unfold outputWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => Q.weight (x' j) (y j)) (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, Q.weight (x j) (y j)) =
      ∏ j ∈ Finset.univ.erase i, Q.weight (x' j) (y j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [hs j (Finset.mem_erase.mp hj).1]
  rw [h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp _ _ _) (Finset.prod_nonneg fun _ _ => Q.nonneg _ _)

theorem privateSum {Q : Channel T} {ε : ℝ} (hp : PureLDP Q ε)
    {x x' : Matrix n T} (i : Fin n) (hs : ∀ j, j ≠ i → x j = x' j)
    (a : Counts n T → ℝ) (ha : ∀ z, 0 ≤ a z) :
    expect Q x a ≤ Real.exp ε * expect Q x' a := by
  rw [expect_eq_sum_outputWeight, expect_eq_sum_outputWeight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (privateReportVector hp i hs y) (ha _)

/-- Each k indexes the probability of returning k, conditional on the observed z. -/
structure Decoder (n T : ℕ) where
  w : Counts n T → Counts n T → ℝ
  positive : ∀ z k, 0 ≤ w z k
  mass : ∀ z, ∑ k, w z k = 1

theorem recoveryFloor {Q : Channel T} {ε η : ℝ} (hp : PureLDP Q ε)
    (hn : 0 < n) (ht : 0 < T) (d : Decoder n T)
    (hsuccess : ∀ x : Matrix n T, 1-η ≤ expect Q x (fun z => d.w z (counts x))) :
    1 / (1 + Real.exp ε) ≤ η := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let t : Fin T := ⟨0,ht⟩
  let x : Matrix n T := fun _ _ => false
  let y : Matrix n T := fun j _ => decide (j = i)
  have he : counts x ≠ counts y := by
    intro hh
    have e := congrArg Fin.val (congrFun hh t)
    simp [x,y,countPos] at e
    exact (Finset.card_pos.mpr ⟨i, by simp⟩).ne' e.symm
  have hpair (z : Counts n T) : d.w z (counts x) + d.w z (counts y) ≤ 1 := by
    rw [← d.mass z, ← Finset.sum_pair he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => d.positive _ k
  have hadd : expect Q y (fun z => d.w z (counts x)) +
      expect Q y (fun z => d.w z (counts y)) ≤ 1 := by
    unfold expect
    rw [← Finset.sum_add_distrib, ← releaseMass_sum Q y]
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_add]
    exact mul_le_of_le_one_right (releaseMass_nonneg Q y z) (hpair z)
  have hp' := privateSum hp (x := x) (x' := y) i
    (fun j hj => by funext k; simp [x,y,hj]) (fun z => d.w z (counts x)) (fun z => d.positive z _)
  have hb : expect Q y (fun z => d.w z (counts x)) ≤ η := by linarith [hsuccess y]
  have hh := (hsuccess x).trans (hp'.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos ε).le))
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp ε)).2
  linarith

end Preprint
