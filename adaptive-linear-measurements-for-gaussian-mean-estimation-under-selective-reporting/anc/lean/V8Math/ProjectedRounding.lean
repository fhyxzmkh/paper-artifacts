import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Transfer one scalar from coordinate j to coordinate i. -/
def projectedPairTransfer (p : I → ℝ) (i j : I) (t : ℝ) (k : I) :=
  p k + (if k = i then t else 0) - (if k = j then t else 0)

/-- Exactly the segment on which both modified coordinates remain between zero and one. -/
def projectedPairSegment (p : I → ℝ) (i j : I) :=
  Icc (max (-p i) (p j-1)) (min (1-p i) (p j))

theorem projected_pair_transfer_sum (p : I → ℝ) (i j : I) (t : ℝ) :
    (∑ k, projectedPairTransfer p i j t k) = ∑ k, p k := by
  simp only [projectedPairTransfer,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

omit [Fintype I] in
theorem projected_pair_transfer_bounds {p : I → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    {i j : I} (hij : i ≠ j) {t : ℝ} (ht : t ∈ projectedPairSegment p i j) (k : I) :
    projectedPairTransfer p i j t k ∈ Icc (0:ℝ) 1 := by
  have hlo₁ := (le_max_left (-p i) (p j-1)).trans ht.1
  have hlo₂ := (le_max_right (-p i) (p j-1)).trans ht.1
  have hhi₁ := ht.2.trans (min_le_left (1-p i) (p j))
  have hhi₂ := ht.2.trans (min_le_right (1-p i) (p j))
  by_cases hi : k = i
  · subst k
    simp only [projectedPairTransfer,ite_true,ite_eq_right hij,sub_zero,mem_Icc]
    exact ⟨by linarith only [hlo₁],by linarith only [hhi₁]⟩
  by_cases hj : k = j
  · subst k
    simp only [projectedPairTransfer,ite_eq_right hi,add_zero,ite_true,mem_Icc]
    exact ⟨by linarith only [hhi₂],by linarith only [hlo₂]⟩
  · simpa only [projectedPairTransfer,ite_eq_right hi,ite_eq_right hj,add_zero,sub_zero] using hp k

private def fractional (p : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => p i ∈ Ioo (0:ℝ) 1

omit [DecidableEq I] in
private theorem fractional_mem {p : I → ℝ} {i : I} :
    i ∈ fractional p ↔ p i ∈ Ioo (0:ℝ) 1 := by
  classical
  simp [fractional]

private theorem projected_pair_transfer_fractional_subset {p : I → ℝ} {i j : I}
    (hi : i ∈ fractional p) (hj : j ∈ fractional p) (t : ℝ) :
    fractional (projectedPairTransfer p i j t) ⊆ fractional p := by
  intro k hk
  by_cases hki : k = i
  · simpa only [hki] using hi
  by_cases hkj : k = j
  · simpa only [hkj] using hj
  rw [fractional_mem] at hk ⊢
  simpa only [projectedPairTransfer,ite_eq_right hki,ite_eq_right hkj,add_zero,sub_zero] using hk

private theorem fractional_pair_ends {p : I → ℝ} {i j : I}
    (hij : i ≠ j) (hi : i ∈ fractional p) (hj : j ∈ fractional p) :
    (fractional (projectedPairTransfer p i j (max (-p i) (p j-1)))).card < (fractional p).card ∧
    (fractional (projectedPairTransfer p i j (min (1-p i) (p j)))).card < (fractional p).card := by
  refine ⟨?_,?_⟩
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (projected_pair_transfer_fractional_subset hi hj _)).mpr
    rcases le_total (-p i) (p j-1) with h | h
    · refine ⟨j,hj,?_⟩
      rw [fractional_mem,max_eq_right h]
      simp only [projectedPairTransfer,ite_eq_right hij.symm,ite_true,add_zero]
      have he : p j - (p j-1) = 1 := by ring
      rw [he]
      simp
    · refine ⟨i,hi,?_⟩
      rw [fractional_mem,max_eq_left h]
      simp [projectedPairTransfer,hij]
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (projected_pair_transfer_fractional_subset hi hj _)).mpr
    rcases le_total (1-p i) (p j) with h | h
    · refine ⟨i,hi,?_⟩
      rw [fractional_mem,min_eq_left h]
      simp only [projectedPairTransfer,ite_eq_right hij,ite_true,sub_zero]
      have he : p i + (1-p i) = 1 := by ring
      rw [he]
      simp
    · refine ⟨j,hj,?_⟩
      rw [fractional_mem,min_eq_right h]
      simp [projectedPairTransfer,hij.symm]

private theorem fractional_second {p : I → ℝ} {m : ℕ}
    (hp : ∀ k, p k ∈ Icc (0:ℝ) 1) (hs : (∑ k, p k) = (m:ℝ)) {i : I}
    (hi : i ∈ fractional p) : ∃ j, j ≠ i ∧ j ∈ fractional p := by
  classical
  by_contra! h
  let S := (Finset.univ.erase i).filter fun k => p k = 1
  have hf (k : I) (hk : k ∈ Finset.univ.erase i) : p k = if p k = 1 then 1 else 0 := by
    by_cases h1 : p k = 1
    · simp only [h1,ite_true]
    have h0 := h k (Finset.mem_erase.mp hk).1
    rw [fractional_mem] at h0
    have hle := (hp k).2
    have hnon := (hp k).1
    have hz : p k = 0 := by
      by_contra! hv
      exact h0 ⟨lt_of_le_of_ne hnon hv.symm,lt_of_le_of_ne hle h1⟩
    rw [ite_eq_right h1,hz]
  have he : (∑ k ∈ Finset.univ.erase i, p k) = (S.card:ℝ) := by
    calc
      _ = ∑ k ∈ Finset.univ.erase i, if p k = 1 then (1:ℝ) else 0 :=
        Finset.sum_congr rfl hf
      _ = _ := by rw [← Finset.sum_filter]; simp [S]
  have hm := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  rw [he,hs] at hm
  rw [fractional_mem] at hi
  have hlt : (S.card:ℝ) < (m:ℝ) := by linarith only [hm, hi.1]
  have hgt : (m:ℝ) < (S.card:ℝ)+1 := by linarith only [hm, hi.2]
  have g₁ : S.card < m := by exact_mod_cast hlt
  have g₂ : m < S.card+1 := by exact_mod_cast hgt
  omega

/-- Pairwise convexity gives a rounded vector of the same total mass with no decrease. -/
theorem projected_round_pair_convex (F : (I → ℝ) → ℝ) (m : ℕ)
    (hF : ∀ p : I → ℝ, (∀ k, p k ∈ Icc (0:ℝ) 1) → (∑ k, p k) = (m:ℝ) →
      ∀ i j, i ≠ j → ConvexOn ℝ (projectedPairSegment p i j)
        (fun t => F (projectedPairTransfer p i j t)))
    {p : I → ℝ} (hp : ∀ k, p k ∈ Icc (0:ℝ) 1) (hs : (∑ k, p k) = (m:ℝ)) :
    ∃ q : I → ℝ, (∀ k, q k = 0 ∨ q k = 1) ∧ (∑ k, q k) = (m:ℝ) ∧ F p ≤ F q := by
  classical
  suffices goal : ∀ (n : ℕ) (p : I → ℝ), (fractional p).card = n →
      (∀ k, p k ∈ Icc (0:ℝ) 1) → (∑ k, p k) = (m:ℝ) →
      ∃ q : I → ℝ, (∀ k, q k = 0 ∨ q k = 1) ∧ (∑ k, q k) = (m:ℝ) ∧ F p ≤ F q by
    exact goal _ p rfl hp hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hcard hp hs
    by_cases hfrac : (fractional p).Nonempty
    · obtain ⟨i, hi⟩ := hfrac
      obtain ⟨j, hji, hj⟩ := fractional_second hp hs hi
      have hij := hji.symm
      have hip := fractional_mem.mp hi
      have hjp := fractional_mem.mp hj
      let A := max (-p i) (p j-1)
      let B := min (1-p i) (p j)
      have hA : A ≤ 0 := max_le (by linarith only [hip.1]) (by linarith only [hjp.2])
      have hB : 0 ≤ B := le_min (by linarith only [hip.2]) (by linarith only [hjp.1])
      have hab := hA.trans hB
      have hbest : F p ≤ max (F (projectedPairTransfer p i j A)) (F (projectedPairTransfer p i j B)) := by
        have h := (hF p hp hs i j hij).le_max_of_mem_Icc
          (x := A) (y := B) (z := 0) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ ⟨hA,hB⟩
        have hzero : projectedPairTransfer p i j 0 = p := by
          funext x
          simp [projectedPairTransfer]
        rwa [hzero] at h
      have hsmall := fractional_pair_ends hij hi hj
      obtain ⟨t, ht, hcard', hFt⟩ :
          ∃ t ∈ projectedPairSegment p i j, (fractional (projectedPairTransfer p i j t)).card < n ∧
            F p ≤ F (projectedPairTransfer p i j t) := by
        rcases le_total (F (projectedPairTransfer p i j A)) (F (projectedPairTransfer p i j B)) with h | h
        · exact ⟨B,⟨hab,le_rfl⟩,hsmall.2.trans_eq hcard,hbest.trans_eq (max_eq_right h)⟩
        · exact ⟨A,⟨le_rfl,hab⟩,hsmall.1.trans_eq hcard,hbest.trans_eq (max_eq_left h)⟩
      obtain ⟨q,hq,hqsum,hFq⟩ := ih _ hcard' _ rfl (projected_pair_transfer_bounds hp hij ht)
        ((projected_pair_transfer_sum p i j t).trans hs)
      exact ⟨q,hq,hqsum,hFt.trans hFq⟩
    · refine ⟨p,fun k => ?_,hs,le_rfl⟩
      have hk : k ∉ fractional p := fun h => hfrac ⟨k,h⟩
      rw [fractional_mem] at hk
      by_contra! h
      exact hk ⟨lt_of_le_of_ne (hp k).1 h.1.symm,lt_of_le_of_ne (hp k).2 h.2⟩

end
end V8.RealModel
