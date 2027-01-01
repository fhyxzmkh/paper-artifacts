import Rotation
import Mathlib.Data.Finset.Powerset
open scoped Classical
open Finset Filter
noncomputable section
namespace Certificate
variable {V : Type} [Fintype V]


abbrev Supports (V : Type) [Fintype V] (d : ℕ) := ↥(powersetCard d (univ : Finset V))

theorem three_count {d : ℕ} (hd : 3 ≤ d) (i j v : V)
    (hij : i ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) (q : ℝ) :
    (∑ t : Supports V d, if i ∈ t.val ∧ j ∈ t.val ∧ v ∈ t.val then q else 0) =
    ((Fintype.card V - 3).choose (d - 3) : ℝ) * q := by
  let F : Finset V := {v,i,j}
  have hf : F.card = 3 := by simp [F,hij,hvi,hvj]
  rw [sum_coe_sort _ (fun t => if i ∈ t ∧ j ∈ t ∧ v ∈ t then q else 0)]
  have hp (t : Finset V) : (i ∈ t ∧ j ∈ t ∧ v ∈ t) ↔ F ⊆ t := by
    simp [F,Finset.insert_subset_iff,and_comm,and_assoc]
  simp_rw [hp]
  rw [← sum_filter,sum_const,card_filter_powersetCard_subset F univ d (subset_univ _)
    (by omega),hf,card_univ,nsmul_eq_mul]

theorem omitted_count (d : ℕ) (i j : V) (hij : i ≠ j) (q : ℝ) :
    (∑ t : Supports V d, if i ∉ t.val ∧ j ∉ t.val then (t.val.card:ℝ)*q else 0) =
    ((Fintype.card V - 2).choose d : ℝ) * ((d:ℝ)*q) := by
  let F : Finset V := {i,j}
  have hf : F.card = 2 := by simp [F,hij]
  have hcard (t : Supports V d) : t.val.card = d := (mem_powersetCard.mp t.property).2
  simp_rw [hcard]
  rw [sum_coe_sort _ (fun t => if i ∉ t ∧ j ∉ t then (d:ℝ)*q else 0),← sum_filter,sum_const]
  have he : ((univ : Finset V).powersetCard d).filter (fun t => i ∉ t ∧ j ∉ t) =
      (univ \ F).powersetCard d := by
    ext t
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,h⟩,hi,hj⟩
      refine ⟨fun v hv => mem_sdiff.mpr ⟨mem_univ _,?_⟩,h⟩
      simp [F]; constructor <;> intro he <;> subst v <;> contradiction
    · rintro ⟨h,hd⟩
      exact ⟨⟨subset_univ _,hd⟩,fun hi => (mem_sdiff.mp (h hi)).2 (by simp [F]),
        fun hj => (mem_sdiff.mp (h hj)).2 (by simp [F])⟩
  rw [he,card_powersetCard,card_sdiff_of_subset (subset_univ _),hf,card_univ,nsmul_eq_mul]


theorem count_identity (k d : ℕ) (hd : 3 ≤ d) (hk : d ≤ k) :
    ((k-2).choose d : ℝ) * d * (d-1:ℝ) * (d-2:ℝ) =
    ((k-3).choose (d-3) : ℝ) * (k-2:ℝ) * ((k:ℝ)-d) * ((k:ℝ)-d-1) := by
  have h₁ := Nat.choose_succ_right_eq (k-2) (d-1)
  have h₂ := Nat.choose_succ_right_eq (k-2) (d-2)
  have h₃ := Nat.add_one_mul_choose_eq (k-3) (d-3)
  rw [show d-1+1=d by omega,show k-2-(d-1)=k-d-1 by omega] at h₁
  rw [show d-2+1=d-1 by omega,show k-2-(d-2)=k-d by omega] at h₂
  rw [show k-3+1=k-2 by omega,show d-3+1=d-2 by omega] at h₃
  by_cases hv : d = k
  · subst d; rw [Nat.choose_eq_zero_of_lt (show k-2 < k by omega)]; simp
  have hh : (k-2).choose d * d * (d-1) * (d-2) =
      (k-3).choose (d-3) * (k-2) * (k-d) * (k-d-1) := by
    rw [h₁,mul_right_comm _ (k-d-1),h₂,mul_right_comm _ (k-d-1),mul_right_comm _ (k-d),← h₃]
    ring
  have he := congrArg (Nat.cast : ℕ → ℝ) hh
  push_cast [Nat.cast_sub (by omega : 1 ≤ k - d),Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_sub (by omega : 2 ≤ d)] at he
  exact he


/-- Uniform support weights, scaled so the sum for each specified
visible triple is exactly (d-1)(d-2). -/
def uniformDesign (V : Type) [Fintype V] (d : ℕ) (hd : 3 ≤ d) (hk : d ≤ Fintype.card V) :
    Design V (Supports V d) (Fintype.card V) ((Fintype.card V:ℝ) - d) := by
  let k := Fintype.card V
  let w : ℝ := (k-3).choose (d-3)
  have hw : 0 < w := by unfold w; exact_mod_cast Nat.choose_pos (by omega : d-3 ≤ k-3)
  let q := ((d:ℝ)-1)*(d-2)/w
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨rfl,by linarith,fun t => t.val,fun _ => q,fun _ => ?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hw.le
  · intro i j v hij hvi hvj
    rw [three_count hd i j v hij hvi hvj q,sub_sub_cancel]
    change w * q = _
    exact mul_div_cancel₀ _ hw.ne'
  · intro i j hij
    rw [omitted_count d i j hij q]
    apply le_of_eq
    unfold q
    field_simp
    have hx := count_identity k d hd hk
    unfold w
    unfold k at hx
    nlinarith only [hx]

theorem uniform_obstruction {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∃ b : ℝ, a^2 < b ∧ b < Real.sqrt (2/Real.pi) ∧
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      {D : Instance I E K} {l r : E → Fin k} {d : ℕ} (hd : 3 ≤ d) (hk : d ≤ k),
      (k:ℝ) - d ≤ a * boundary k →
      Ballots D l r (uniformDesign (Fin k) d hd (by simpa using hk)) →
      WeightedOrders D l r k b → ExactRank D := by
  obtain ⟨b,hb,hb',hg⟩ := obstruction_from_ballots ha
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hg] with k h
  intro I E K _ _ D l r d hd hk hs C ho
  have he : (Fintype.card (Fin k):ℝ) = k := by simp
  have ht : (Fintype.card (Fin k):ℝ) - d ≤ a * boundary (Fintype.card (Fin k)) := by rwa [he]
  have hn : 0 ≤ (Fintype.card (Fin k):ℝ) - d := sub_nonneg.mpr (by rw [he]; exact_mod_cast hk)
  have hh : ∀ {I E K V S : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S]
      {D : Instance I E K} {l r : E → V} {s : ℝ}
      {B : Design V S (Fintype.card (Fin k)) s},
      0 ≤ s → s ≤ a * boundary (Fintype.card (Fin k)) → Ballots D l r B →
      WeightedOrders D l r (Fintype.card (Fin k)) b → ExactRank D := by
    rw [he]; exact h
  exact hh hn ht C (by rwa [he])

#print axioms uniform_obstruction

end Certificate