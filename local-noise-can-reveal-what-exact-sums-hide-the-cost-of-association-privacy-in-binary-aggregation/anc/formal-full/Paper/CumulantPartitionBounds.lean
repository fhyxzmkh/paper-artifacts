import Paper.CumulantPartitions
import Paper.WalshAffine
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {j : ℕ}

private noncomputable def partitionLabel (P : Finpartition (Finset.univ : Finset (Fin j)))
    (i : Fin j) : Fin j := (P.part i).min' (P.part_nonempty.mpr (Finset.mem_univ i))

private theorem partitionLabel_eq_iff (P : Finpartition (Finset.univ : Finset (Fin j))) (a b : Fin j) :
    partitionLabel P a = partitionLabel P b ↔ P.part a = P.part b := by
  have ha : partitionLabel P a ∈ P.part a := Finset.min'_mem _ _
  have hb : partitionLabel P b ∈ P.part b := Finset.min'_mem _ _
  constructor
  · intro h
    exact P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ _))
      (P.part_mem.mpr (Finset.mem_univ _)) (h ▸ ha) hb
  · intro h
    unfold partitionLabel
    congr

private theorem partitionLabel_injective :
    Function.Injective (partitionLabel (j := j)) := by
  intro P Q h
  have he (a b : Fin j) : P.part a = P.part b ↔ Q.part a = Q.part b := by
    rw [← partitionLabel_eq_iff, ← partitionLabel_eq_iff, h]
  have hp (a : Fin j) : P.part a = Q.part a := by
    ext b
    rw [P.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a),
      Q.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a), he]
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB ha, hp]
    exact Q.part_mem.mpr (Finset.mem_univ _)
  · intro hB
    obtain ⟨a,ha⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB ha, ← hp]
    exact P.part_mem.mpr (Finset.mem_univ _)

theorem finpartition_card_le_self_pow (j : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin j))) ≤ j^j := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (partitionLabel_injective (j := j))

theorem finpartition_card_parts_le (P : Finpartition (Finset.univ : Finset (Fin j))) :
    P.parts.card ≤ j := by
  calc
    _ = ∑ _B ∈ P.parts, 1 := by simp
    _ ≤ ∑ B ∈ P.parts, B.card := Finset.sum_le_sum (fun B hB => Finset.card_pos.mpr (P.nonempty_of_mem_parts hB))
    _ = j := by simpa using P.sum_card_parts

theorem finpartition_card_parts_lt_of_ne_bot
    (P : Finpartition (Finset.univ : Finset (Fin j))) (hP : P ≠ ⊥) :
    P.parts.card < j := by
  have hB : ∃ B ∈ P.parts, 1 < B.card := by
    by_contra! hno
    apply hP
    apply Finpartition.ext
    ext B
    constructor
    · intro h
      have hb : 0 < B.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts h)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm (hno B h) hb)
      rw [ha]
      exact Finpartition.mem_bot_iff.mpr ⟨a,Finset.mem_univ a,rfl⟩
    · intro h
      obtain ⟨a,_,ha⟩ := Finpartition.mem_bot_iff.mp h
      have hm : a ∈ P.part a := P.mem_part (Finset.mem_univ a)
      have hp : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_univ a)
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp
        (le_antisymm (hno _ hp) (Finset.card_pos.mpr ⟨a,hm⟩))
      have hab : a = b := Finset.mem_singleton.mp (hb ▸ hm)
      rw [hab] at ha
      exact (ha.symm.trans hb.symm) ▸ hp
  calc
    _ = ∑ _B ∈ P.parts, 1 := by simp
    _ < ∑ B ∈ P.parts, B.card :=
      Finset.sum_lt_sum (fun B h => Finset.card_pos.mpr (P.nonempty_of_mem_parts h)) hB
    _ = j := by simpa using P.sum_card_parts

private theorem finpartition_prod_real_factorials_le
    (P : Finpartition (Finset.univ : Finset (Fin j))) :
    (∏ B ∈ P.parts, (B.card.factorial : ℝ)) ≤ (j.factorial : ℝ) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum P.parts Finset.card)
  rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

private theorem abs_prod_sub_prod_le_weighted {α : Type*} (s : Finset α)
    (f g M : α → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hM : ∀ a ∈ s, 0 ≤ M a)
    (hf : ∀ a ∈ s, |f a| ≤ M a) (hg : ∀ a ∈ s, |g a| ≤ M a)
    (hd : ∀ a ∈ s, |f a-g a| ≤ e * M a) :
    |(∏ a ∈ s, f a) - ∏ a ∈ s, g a| ≤ (s.card : ℝ)*e*∏ a ∈ s, M a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h₁ : |∏ b ∈ s, f b| ≤ ∏ b ∈ s, M b := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _)
        (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have h₂ := ih (fun b hb => hM b (Finset.mem_insert_of_mem hb))
      (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hg b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have ha₀ := hM a (Finset.mem_insert_self _ _)
    have hs₀ : 0 ≤ ∏ b ∈ s, M b := Finset.prod_nonneg (fun b hb => hM b (Finset.mem_insert_of_mem hb))
    rw [show f a*(∏ b ∈ s, f b) - g a*(∏ b ∈ s, g b) =
      (f a-g a)*(∏ b ∈ s, f b) + g a*((∏ b ∈ s, f b)-(∏ b ∈ s, g b)) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ e*M a*(∏ b ∈ s, M b) + M a*((s.card : ℝ)*e*(∏ b ∈ s, M b)) := add_le_add
        (mul_le_mul (hd a (Finset.mem_insert_self _ _)) h₁ (abs_nonneg _) (mul_nonneg he ha₀))
        (mul_le_mul (hg a (Finset.mem_insert_self _ _)) h₂ (abs_nonneg _) ha₀)
      _ = _ := by ring

theorem partitionWeightedSum_abs_sub_le {κ κ' : ℕ → ℝ} {D C e : ℝ}
    (hD : 1 ≤ D) (hC : 1 ≤ C) (he : 0 ≤ e)
    (hκ : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → |κ ℓ| ≤ D*(ℓ.factorial : ℝ)*C^ℓ)
    (hκ' : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → |κ' ℓ| ≤ D*(ℓ.factorial : ℝ)*C^ℓ)
    (hdiff : ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → |κ ℓ-κ' ℓ| ≤ e) :
    |partitionWeightedSum (Finset.univ : Finset (Fin j)) κ -
      partitionWeightedSum (Finset.univ : Finset (Fin j)) κ'| ≤
      (j : ℝ)^j * j * e * D^j * (j.factorial : ℝ) * C^j := by
  let M (B : Finset (Fin j)) := D*(B.card.factorial : ℝ)*C^B.card
  have hD₀ : 0 ≤ D := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hM₁ (B : Finset (Fin j)) : 1 ≤ M B := by
    have hf : (1 : ℝ) ≤ (B.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos B.card
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hf) (one_le_pow₀ hC)
  have hterm (P : Finpartition (Finset.univ : Finset (Fin j))) :
      |(∏ B ∈ P.parts, κ B.card) - ∏ B ∈ P.parts, κ' B.card| ≤
        (j : ℝ)*e*(D^j * (j.factorial : ℝ) * C^j) := by
    have hb (B : Finset (Fin j)) (hB : B ∈ P.parts) : 0 < B.card ∧ B.card ≤ j := by
      refine ⟨Finset.card_pos.mpr (P.nonempty_of_mem_parts hB), ?_⟩
      simpa using (Finset.card_le_univ B)
    have H := abs_prod_sub_prod_le_weighted P.parts (fun B => κ B.card) (fun B => κ' B.card) M he
      (fun B _ => zero_le_one.trans (hM₁ B))
      (fun B h => hκ _ (hb B h).1 (hb B h).2)
      (fun B h => hκ' _ (hb B h).1 (hb B h).2)
      (fun B h => (hdiff _ (hb B h).1 (hb B h).2).trans (le_mul_of_one_le_right he (hM₁ B)))
    apply H.trans
    have hparts := finpartition_card_parts_le P
    have hp (P : Finpartition (Finset.univ : Finset (Fin j))) : ∏ B ∈ P.parts, M B ≤
        D^j * (j.factorial : ℝ) * C^j := by
      have hsum : ∑ B ∈ P.parts, B.card = j := by simpa using P.sum_card_parts
      unfold M
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum, hsum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hD (finpartition_card_parts_le P))
        (finpartition_prod_real_factorials_le P) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
        (pow_nonneg hD₀ _)) (pow_nonneg hC₀ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hparts) he) (hp P)
      (Finset.prod_nonneg (fun B _ => (hM₁ B).trans' zero_le_one)) (by positivity)
  unfold partitionWeightedSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ P : Finpartition (Finset.univ : Finset (Fin j)),
        |(∏ B ∈ P.parts, κ B.card) - ∏ B ∈ P.parts, κ' B.card| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P : Finpartition (Finset.univ : Finset (Fin j)),
        (j : ℝ)*e*(D^j * (j.factorial : ℝ) * C^j) := Finset.sum_le_sum (fun P _ => hterm P)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hCard : (Fintype.card (Finpartition (Finset.univ : Finset (Fin j))) : ℝ) ≤ (j : ℝ)^j := by
        exact_mod_cast finpartition_card_le_self_pow j
      exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

end Paper

