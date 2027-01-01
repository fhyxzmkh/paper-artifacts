import Fluctuation
import Mathlib.Data.Finset.Powerset
open Finset
set_option maxHeartbeats 1500000
noncomputable section
namespace Dropout
variable {ι : Type*} [DecidableEq ι]

/-- Erasing i from a roster that contains it, preserving a side condition. -/
theorem erase_count (I : Finset ι) (m : ℕ) (i : ι) (hi : i ∈ I)
    (P : Finset ι → Prop) [DecidablePred P]
    (he : ∀ S : Finset ι, P (S.erase i) ↔ P S) :
    ((powersetCard (m+1) I).filter (fun S => i ∈ S ∧ P S)).card =
      ((powersetCard m (I.erase i)).filter P).card := by
  apply card_bij (fun S _ => S.erase i)
  · intro S hS
    obtain ⟨h,hiS,hP⟩ := mem_filter.mp hS
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨erase_subset_erase i h1,by rw [card_erase_of_mem hiS,h2]; omega⟩,(he S).mpr hP⟩
  · intro S hS T hT eq
    have h := congrArg (insert i) eq
    rwa [insert_erase (mem_filter.mp hS).2.1,insert_erase (mem_filter.mp hT).2.1] at h
  · intro S hS
    obtain ⟨h,hP⟩ := mem_filter.mp hS
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
    obtain ⟨h3,h4⟩ := subset_erase.mp h1
    have hp := (he (insert i S)).mp (by rwa [erase_insert h4])
    exact ⟨insert i S, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hi,h3⟩,by rw [card_insert_of_notMem h4,h2]⟩,
      mem_insert_self _ _,hp⟩,erase_insert h4⟩

theorem one_inclusion (I : Finset ι) (m : ℕ) (i : ι) (hi : i ∈ I) :
    ((powersetCard (m+1) I).filter (fun S => i ∈ S)).card =
      (I.card-1).choose m := by
  have h := erase_count I m i hi (fun _ => True) (fun _ => Iff.rfl)
  simpa [card_powersetCard,card_erase_of_mem hi] using h

def bitAt (i : ι) (S : Finset ι) : ℝ := if i ∈ S then 1 else 0

def secondCount (l m : ℕ) : ℝ := if m=0 then 0 else ((l-2).choose (m-1) : ℝ)

theorem actual_pairs (I : Finset ι) (m : ℕ) (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
    (∑ S ∈ powersetCard (m+1) I, (1:ℝ)*(bitAt i S*bitAt j S)) =
      secondCount I.card m + (if j=i then ((I.card-1).choose m : ℝ)-secondCount I.card m else 0) := by
  by_cases h : j=i
  · subst j
    have hd (S : Finset ι) : 1*(bitAt i S*bitAt i S) = if i ∈ S then 1 else 0 := by
      unfold bitAt
      split <;> norm_num
    rw [sum_congr rfl (fun S _ => hd S), sum_boole,one_inclusion I m i hi,ite_eq_left rfl]
    ring
  rw [ite_eq_right h,add_zero]
  have hh (S : Finset ι) : 1*(bitAt i S*bitAt j S) = if i ∈ S ∧ j ∈ S then 1 else 0 := by
    unfold bitAt
    split_ifs <;> simp_all
  simp_rw [hh]
  rw [sum_boole,erase_count I m i hi (fun S => j ∈ S)
    (fun S => by simp [h])]
  cases m with
  | zero => simp [secondCount]
  | succ m =>
    rw [one_inclusion _ m j (mem_erase.mpr ⟨h,hj⟩), card_erase_of_mem hi]
    simp [secondCount, Nat.sub_sub]

theorem picked_sum (I S : Finset ι) (h : S ⊆ I) (x : ι → ℝ) :
    (∑ i ∈ I, bitAt i S*x i) = ∑ i ∈ S, x i := by
  have he : I.filter (fun i => i ∈ S) = S := by
    ext i
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hi => h hi
  simp only [bitAt,ite_mul,one_mul,zero_mul,← sum_filter,he]

/-- Complete conditional finite-population estimate for the uniform
    m-subset law, with arbitrary real coordinates and all ties allowed. -/
theorem roster_square (I : Finset ι) (m : ℕ) (hm : m ≤ I.card) (x : ι → ℝ) :
    ((I.card:ℝ)-m)*(∑ S ∈ powersetCard m I, ∑ i ∈ S, (x i)^2) ≤
      (I.card:ℝ)*(∑ S ∈ powersetCard m I, (∑ i ∈ S, x i)^2) := by
  cases m with
  | zero => simp
  | succ n =>
    let A := powersetCard (n+1) I
    let p := ((I.card-1).choose n : ℝ)
    let u := secondCount I.card n
    have h1 (i) (hi : i ∈ I) : ∑ S ∈ A, (1:ℝ)*bitAt i S = p := by
      simp only [A,bitAt,one_mul,sum_boole,one_inclusion I n i hi,p]
    have h2 := actual_pairs I n
    have hcnt (S) (h : S ∈ A) : ∑ i ∈ I, bitAt i S = ((n+1:ℕ):ℝ) := by
      have ht := picked_sum I S (mem_powersetCard.mp h).1 (fun _ => 1)
      simpa [(mem_powersetCard.mp h).2] using ht
    have hn : I.Nonempty := card_pos.mp (by omega)
    have hr := inclusion_relation I A (fun _ => 1) bitAt ((n+1:ℕ):ℝ) p u hn hcnt h1 h2
    have hs := sample_square I A (fun _ => 1) bitAt x p u h2
    have hsq (S) (h : S ∈ A) : (1:ℝ)*(∑ i ∈ I, bitAt i S*x i)^2 =
        (∑ i ∈ S, x i)^2 := by rw [one_mul,picked_sum I S (mem_powersetCard.mp h).1]
    rw [sum_congr rfl hsq] at hs
    have ht : (∑ S ∈ A, ∑ i ∈ S, (x i)^2) = p*(∑ i ∈ I, (x i)^2) := by
      have hu (S) (h : S ∈ A) := (picked_sum I S (mem_powersetCard.mp h).1
        (fun i => (x i)^2)).symm
      rw [sum_congr rfl hu,sum_comm,mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← sum_mul]
      simp only [one_mul] at h1
      rw [h1 i hi]
    have hpos : 0 ≤ p := by unfold p; positivity
    have hu : 0 ≤ u := by unfold u secondCount; split <;> positivity
    have hl : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hn
    have hle : u ≤ p := by
      rcases hl.eq_or_lt with h|h
      · have h0 : I.card = 1 := by exact_mod_cast h.symm
        have : n=0 := by omega
        simpa [u,this,secondCount] using hpos
      apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
      rw [hr]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hm) 1) hpos
    have hpu : (I.card:ℝ)*u ≤ p*((n+1:ℕ):ℝ) := by linarith
    rw [hs,ht]
    have hq : 0 ≤ ∑ i ∈ I, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hpu hq,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) hu) (sq_nonneg (∑ i ∈ I, x i))]

/-- A given m-roster inside I has exactly this many completions to an
    s-roster on N. This covers m=0 as well as ties among the observed positions. -/
theorem completions (N I T : Finset ι) (s : ℕ)
    (hi : I ⊆ N) (ht : T ⊆ I) (hs : T.card ≤ s) :
    ((powersetCard s N).filter (fun S => S ∩ I = T)).card =
      (N.card-I.card).choose (s-T.card) := by
  rw [← card_sdiff_of_subset hi,← card_powersetCard]
  have he (S : Finset ι) (hh : S ∩ I = T) : S \ I ∪ T = S := by
    ext a
    rw [← hh]
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  apply card_bij (fun S _ => S \ I)
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
    apply mem_powersetCard.mpr
    constructor
    · intro a ha
      exact mem_sdiff.mpr ⟨h3 (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    have hd : Disjoint (S \ I) T := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (ht hb)
    have hc := card_union_of_disjoint hd
    rw [he S h2] at hc
    omega
  · intro S hS V hV eq
    rw [← he S (mem_filter.mp hS).2,← he V (mem_filter.mp hV).2,eq]
  · intro V hV
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp hV
    have hd : Disjoint V T := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hv ha)).2 (ht hb)
    refine ⟨V ∪ T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact union_subset (fun _ ha => (mem_sdiff.mp (hv ha)).1) (ht.trans hi)
    · rw [card_union_of_disjoint hd,hc]; omega
    · ext a
      simp only [mem_inter,mem_union]
      have h : a ∈ V → a ∉ I := fun h => (mem_sdiff.mp (hv h)).2
      have hh : a ∈ T → a ∈ I := fun h => ht h
      tauto
    · ext a
      simp only [mem_sdiff,mem_union]
      have h : a ∈ V → a ∉ I := fun h => (mem_sdiff.mp (hv h)).2
      have hh : a ∈ T → a ∈ I := fun h => ht h
      tauto

/-- Conditional geometric estimate with q/m and z^2 explicitly normalized.
    Multiply both sides by the common number of completions to count all
    global rosters of a fixed local size. -/
theorem uniform_window (I : Finset ι) (m : ℕ) (hm : m ≤ I.card) (x : ι → ℝ) :
    (∑ S ∈ powersetCard m I,
      (1-(m:ℝ)/I.card)*((∑ i ∈ S, (x i)^2)/m)/m) ≤
    ∑ S ∈ powersetCard m I, ((∑ i ∈ S, x i)/(m:ℝ))^2 := by
  by_cases hz : m=0
  · simp [hz]
  have hi : (0:ℝ) < I.card := by exact_mod_cast (show 0 < I.card by omega)
  have h : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [div_pow]
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
  have he := roster_square I m hm x
  field_simp
  linarith

end Dropout

#print axioms Dropout.erase_count
#print axioms Dropout.one_inclusion
#print axioms Dropout.actual_pairs
#print axioms Dropout.picked_sum
#print axioms Dropout.roster_square
#print axioms Dropout.completions
#print axioms Dropout.uniform_window
