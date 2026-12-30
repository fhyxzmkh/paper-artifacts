import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Paper.SwapCumulant

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private theorem sup_parts_erase_part {s : Finset α} (P : Finpartition s) {a : α} (ha : a ∈ s) :
    (P.parts.erase (P.part a)).sup id = s \ P.part a := by
  ext x
  rw [Finset.mem_sup, Finset.mem_sdiff]
  constructor
  · rintro ⟨u, hu, hxu⟩
    have hu' := Finset.mem_erase.mp hu
    exact ⟨P.le hu'.2 hxu, fun h => hu'.1 (P.eq_of_mem_parts hu'.2 (P.part_mem.mpr ha) hxu h)⟩
  · rintro ⟨hxs,hxnot⟩
    obtain ⟨u,hu,hxu⟩ := P.exists_mem hxs
    exact ⟨u,Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ hxu),hu⟩,hxu⟩

private def blocksContaining (s : Finset α) (a : α) : Finset (Finset α) :=
  s.powerset.filter (fun u => a ∈ u)

private theorem mem_blocksContaining {s : Finset α} {a : α} {u : Finset α} :
    u ∈ blocksContaining s a ↔ u ⊆ s ∧ a ∈ u := by simp [blocksContaining]

private noncomputable def erasePartitionPart {s : Finset α} (P : Finpartition s)
    {a : α} (ha : a ∈ s) : Finpartition (s \ P.part a) :=
  P.ofSubset (Finset.erase_subset _ _) (sup_parts_erase_part P ha)

private def extendPartitionBlock {s u : Finset α} (hsub : u ⊆ s) (hu : u.Nonempty)
    (P : Finpartition (s \ u)) : Finpartition s :=
  P.extend hu.ne_empty Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hsub)

private theorem parts_extendPartitionBlock {s u : Finset α} (hsub : u ⊆ s) (hu : u.Nonempty)
    (P : Finpartition (s \ u)) : (extendPartitionBlock hsub hu P).parts = insert u P.parts := rfl

private theorem finpartition_heq_of_parts_eq {s t : Finset α} (he : s = t)
    {P : Finpartition s} {Q : Finpartition t} (hparts : P.parts = Q.parts) : HEq P Q := by
  subst t
  exact heq_of_eq (Finpartition.ext hparts)

/-- A set partition with a distinguished element is exactly its block containing
that element together with a partition of the remaining elements. -/
noncomputable def partitionSplit {s : Finset α} {a : α} (ha : a ∈ s) :
    Finpartition s ≃ Σ u : blocksContaining s a, Finpartition (s \ u.val) where
  toFun P :=
    ⟨⟨P.part a, mem_blocksContaining.mpr ⟨P.part_subset a, P.mem_part ha⟩⟩, erasePartitionPart P ha⟩
  invFun v :=
    extendPartitionBlock (mem_blocksContaining.mp v.1.property).1
      ⟨a,(mem_blocksContaining.mp v.1.property).2⟩ v.2
  left_inv P := by
    apply Finpartition.ext
    change insert (P.part a) (P.parts.erase (P.part a)) = P.parts
    exact Finset.insert_erase (P.part_mem.mpr ha)
  right_inv v := by
    obtain ⟨⟨u,hu⟩,P⟩ := v
    obtain ⟨hsub,hm⟩ := mem_blocksContaining.mp hu
    let Q := extendPartitionBlock hsub ⟨a,hm⟩ P
    have hQ : Q.parts = insert u P.parts := rfl
    have hpart : Q.part a = u := Q.part_eq_of_mem (by rw [hQ]; exact Finset.mem_insert_self _ _) hm
    apply Sigma.ext
    · exact Subtype.ext hpart
    · apply finpartition_heq_of_parts_eq (congrArg (s \ ·) hpart)
      change Q.parts.erase (Q.part a) = P.parts
      rw [hpart, hQ, Finset.erase_insert]
      intro hmem
      exact (Finset.mem_sdiff.mp (P.le hmem hm)).2 hm

noncomputable def partitionWeightedSum (s : Finset α) (κ : ℕ → ℝ) : ℝ :=
  ∑ P : Finpartition s, ∏ B ∈ P.parts, κ B.card

theorem partitionWeightedSum_split {s : Finset α} {a : α} (ha : a ∈ s) (κ : ℕ → ℝ) :
    partitionWeightedSum s κ =
      ∑ u : blocksContaining s a, κ u.val.card * partitionWeightedSum (s \ u.val) κ := by
  unfold partitionWeightedSum
  calc
    _ = ∑ v : Σ u : blocksContaining s a, Finpartition (s \ u.val),
        κ v.1.val.card * ∏ B ∈ v.2.parts, κ B.card :=
      Fintype.sum_equiv (partitionSplit ha) _ _ (fun P => by
        change (∏ B ∈ P.parts, κ B.card) =
          κ (P.part a).card * ∏ B ∈ P.parts.erase (P.part a), κ B.card
        exact (Finset.mul_prod_erase P.parts _ (P.part_mem.mpr ha)).symm)
    _ = _ := by rw [Fintype.sum_sigma]; simp only [Finset.mul_sum]

private def containingBlockEquivErase {s : Finset α} {a : α} (ha : a ∈ s) :
    (blocksContaining s a : Type _) ≃ ((s.erase a).powerset : Type _) where
  toFun u := ⟨u.val.erase a, Finset.mem_powerset.mpr (fun _ hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      (mem_blocksContaining.mp u.property).1 (Finset.mem_of_mem_erase hx)⟩)⟩
  invFun u := ⟨insert a u.val,
    mem_blocksContaining.mpr ⟨Finset.insert_subset ha
      ((Finset.mem_powerset.mp u.property).trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩⟩
  left_inv u := Subtype.ext (Finset.insert_erase (mem_blocksContaining.mp u.property).2)
  right_inv u := Subtype.ext (Finset.erase_insert (fun hu =>
    (Finset.notMem_erase _ _) ((Finset.mem_powerset.mp u.property) hu)))

noncomputable def bellMoment (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 =>
    ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * κ (i+1) * bellMoment κ (n-i)
termination_by n => n
decreasing_by omega

/-- The Bell recurrence computes the sum over set partitions of the products
of the cumulants indexed by their block sizes. -/
theorem partitionWeightedSum_eq_bellMoment (κ : ℕ → ℝ) (s : Finset α) :
    partitionWeightedSum s κ = bellMoment κ s.card := by
  generalize h : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp h
      subst s
      unfold partitionWeightedSum
      have hp (P : Finpartition (∅ : Finset α)) : P.parts = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact P.ne_empty hu (Finset.subset_empty.mp (P.le hu))
      let _ : Unique (Finpartition (∅ : Finset α)) :=
        { default := Finpartition.empty _
          uniq := fun P => Finpartition.ext ((hp P).trans (hp (Finpartition.empty _)).symm) }
      have he : Fintype.card (Finpartition (∅ : Finset α)) = 1 := Fintype.card_unique
      simp only [hp, Finset.prod_empty, Finset.sum_const, Finset.card_univ, he, one_nsmul, bellMoment]
    | succ n =>
      obtain ⟨a,ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      have hcard : (s.erase a).card = n := by rw [Finset.card_erase_of_mem ha, h]; omega
      rw [partitionWeightedSum_split ha]
      calc
        _ = ∑ u : (s.erase a).powerset, κ (u.val.card+1) * bellMoment κ (n-u.val.card) := by
          refine Fintype.sum_equiv (containingBlockEquivErase ha) _ _ (fun u => ?_)
          have hu := (mem_blocksContaining.mp u.property)
          have hec : (u.val.erase a).card + 1 = u.val.card := by
            rw [Finset.card_erase_of_mem hu.2]
            have hp : 0 < u.val.card := Finset.card_pos.mpr ⟨a,hu.2⟩
            omega
          have hsub : (s \ u.val).card = n - (u.val.erase a).card := by
            rw [Finset.card_sdiff_of_subset hu.1, h]
            omega
          have hsub' : (s \ u.val).card < n+1 := by
            rw [Finset.card_sdiff_of_subset hu.1, h]
            have hp : 0 < u.val.card := Finset.card_pos.mpr ⟨a,hu.2⟩
            omega
          change κ u.val.card * partitionWeightedSum (s \ u.val) κ =
            κ ((u.val.erase a).card+1) * bellMoment κ (n-(u.val.erase a).card)
          have hlt : n-(u.val.erase a).card < n+1 := by omega
          rw [hec, ih _ hlt _ hsub]
        _ = ∑ u ∈ (s.erase a).powerset, κ (u.card+1) * bellMoment κ (n-u.card) :=
          Finset.sum_coe_sort ((s.erase a).powerset) (fun u : Finset α =>
            κ (u.card+1) * bellMoment κ (n-u.card))
        _ = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * κ (i+1) * bellMoment κ (n-i) := by
          rw [Finset.sum_powerset, hcard]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_powersetCard i (s.erase a) (fun b => κ (b+1) * bellMoment κ (n-b)),
            hcard, nsmul_eq_mul, ← mul_assoc]
        _ = _ := (bellMoment.eq_2 κ n).symm

theorem bellMoment_realCumulant {m : ℕ → ℝ} (hm : m 0 = 1) (j : ℕ) :
    bellMoment (realCumulant m) j = m j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [bellMoment, hm]
    | succ n =>
      rw [bellMoment, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, bellMoment.eq_1, mul_one]
      have ht : ∑ i ∈ Finset.range n, (n.choose i : ℝ) * realCumulant m (i+1) *
            bellMoment (realCumulant m) (n-i) =
          ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * m (i+1) * realCumulant m (n-i) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h₁ : n-1-i+1 = n-i := by omega
        have h₂ : n-(n-1-i) = i+1 := by omega
        have h₃ : n.choose (n-1-i) = n.choose (i+1) := by
          rw [← show n-(i+1) = n-1-i by omega]
          exact Nat.choose_symm (by omega)
        rw [h₁, h₂, h₃, ih (i+1) (by omega), mul_right_comm]
      rw [ht, realCumulant]
      ring

theorem projectionMoment_eq_partition_sum {A : Type*} [Fintype A]
    (p z : A → ℝ) (hm : ∑ a, p a = 1) (j : ℕ) :
    projectionMoment p z j =
      ∑ P : Finpartition (Finset.univ : Finset (Fin j)),
        ∏ B ∈ P.parts, projectionCumulant p z B.card := by
  change projectionMoment p z j =
    partitionWeightedSum (Finset.univ : Finset (Fin j)) (realCumulant (projectionMoment p z))
  rw [partitionWeightedSum_eq_bellMoment, Finset.card_univ, Fintype.card_fin,
    bellMoment_realCumulant]
  simpa only [projectionMoment, pow_zero, mul_one] using hm

end Paper

