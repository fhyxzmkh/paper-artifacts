import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
open scoped Classical BigOperators
open Filter Finset
namespace Certificate


variable {V : Type}

/-- Independent signs indexed by subsets. -/
def spin (x : Finset V) (i : V) : ℝ := if i ∈ x then 1 else -1

def voteSign (m : ℕ) (x : Finset V) : ℝ := if m < x.card then 1 else -1

theorem wallis_majority (m : ℕ) :
    Real.sqrt (2 / Real.pi) * (2:ℝ)^(2*m) ≤
    Real.sqrt (2*m+1) * ((2*m).choose m : ℝ) := by
  have hw := Real.Wallis.W_le m
  rw [Real.Wallis.W_eq_factorial_ratio] at hw
  have hf : ((2*m).choose m:ℝ) * (m.factorial:ℝ) * m.factorial = (2*m).factorial := by
    exact_mod_cast (show (2*m).choose m * m.factorial * m.factorial = (2*m).factorial by
      simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m)
  have hpos := Nat.factorial_pos (2*m)
  have hm := Nat.factorial_pos m
  rw [div_le_iff₀ (by positivity),← hf] at hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← pow_mul,show 2*m*2 = 4*m by omega,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(m.factorial:ℝ)^4)
  linarith only [hw]


theorem pivotal {s : Finset V} {m : ℕ} (hs : s.card = 2*m+1) {i : V} (hi : i ∈ s) :
    ∑ x ∈ s.powerset, spin x i * voteSign m x = 2 * ((2*m).choose m:ℝ) := by
  let t := s.erase i
  have ht : i ∉ t := notMem_erase _ _
  have hc : t.card = 2*m := by unfold t; rw [card_erase_of_mem hi,hs]; omega
  rw [show s = insert i t from (insert_erase hi).symm,sum_powerset_insert ht,← sum_add_distrib]
  calc
    _ = ∑ x ∈ t.powerset, if x.card = m then (2:ℝ) else 0 := by
      apply sum_congr rfl
      intro x hx
      have he : i ∉ x := fun h => ht (mem_powerset.mp hx h)
      simp only [spin,he,mem_insert_self,ite_true,ite_false,voteSign,card_insert_of_notMem he]
      split_ifs <;> first | norm_num; done | omega
    _ = _ := by
      rw [← sum_filter,← powersetCard_eq_filter,sum_const,card_powersetCard,hc,nsmul_eq_mul,mul_comm]

theorem flip_abs (s : Finset V) (w : V → ℝ) (a : ℝ) :
    (∑ x ∈ s.powerset, |a + ∑ i ∈ s, spin x i * w i|) =
    ∑ x ∈ s.powerset, |a + ∑ i ∈ s, spin x i * (|w i|)| := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    have h (u : V → ℝ) :
        (∑ x ∈ (insert i s).powerset, |a + ∑ j ∈ insert i s, spin x j * u j|) =
        (∑ x ∈ s.powerset, |a - u i + ∑ j ∈ s, spin x j * u j|) +
        ∑ x ∈ s.powerset, |a + u i + ∑ j ∈ s, spin x j * u j| := by
      rw [sum_powerset_insert hi]
      congr 1
      · apply sum_congr rfl
        intro x hx
        have he : i ∉ x := fun h => hi (mem_powerset.mp hx h)
        rw [sum_insert hi,show spin x i = -1 by simp [spin,he]]
        congr 1; ring
      · apply sum_congr rfl
        intro x hx
        have he (j) (hj : j ∈ s) : spin (insert i x) j * u j = spin x j * u j := by
          simp [spin,show j ≠ i from ne_of_mem_of_not_mem hj hi]
        rw [sum_insert hi,show spin (insert i x) i = 1 by simp [spin],sum_congr rfl he]
        congr 1; ring
    rw [h w,h (fun j => |w j|),ih,ih]
    by_cases hp : 0 ≤ w i
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (not_le.mp hp),sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem row_odd {s : Finset V} {m : ℕ} (hs : s.card = 2*m+1) (w : V → ℝ) :
    Real.sqrt (2/Real.pi) * (∑ i ∈ s, |w i|) * (s.powerset.card:ℝ) ≤
    Real.sqrt s.card * ∑ x ∈ s.powerset, |∑ i ∈ s, spin x i * w i| := by
  have h : (∑ i ∈ s, |w i|) * (2 * ((2*m).choose m:ℝ)) ≤
      ∑ x ∈ s.powerset, |∑ i ∈ s, spin x i * w i| := by
    have hf := flip_abs s w 0
    simp only [zero_add] at hf
    rw [hf,sum_mul]
    calc
      _ = ∑ i ∈ s, ∑ x ∈ s.powerset, spin x i * |w i| * voteSign m x := by
        apply sum_congr rfl
        intro i hi
        rw [← pivotal hs hi,mul_sum]
        apply sum_congr rfl
        intros; ring
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro x _
        rw [← sum_mul]
        unfold voteSign
        split
        · rw [mul_one]; exact le_abs_self _
        · rw [mul_neg_one]; exact neg_le_abs _
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  rw [card_powerset,hs]
  push_cast
  rw [pow_succ]
  have h0 := mul_le_mul_of_nonneg_right (wallis_majority m)
    (show 0 ≤ 2 * ∑ i ∈ s, |w i| by positivity)
  linarith only [h0]


theorem row_bound [Fintype V] (w : V → ℝ) (i : V) (hi : w i = 0) :
    Real.sqrt (2/Real.pi) * (∑ j, |w j|) ≤
    Real.sqrt (Fintype.card V) * (𝔼 x : Finset V, |∑ j, spin x j * w j|) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  let s := (univ : Finset V)
  have hcard : s.card = Fintype.card V := card_univ
  have he : s.powerset = univ := by ext; simp [s]
  rw [expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ (by positivity),← he]
  rcases Nat.even_or_odd (Fintype.card V) with ⟨m,hm⟩ | ⟨m,hm⟩
  · let t := s.erase i
    have ht : t.card = 2*(m-1)+1 := by
      unfold t
      rw [card_erase_of_mem (mem_univ i),hcard]
      omega
    have hn : i ∉ t := notMem_erase _ _
    have hs : s = insert i t := (insert_erase (mem_univ i)).symm
    have hsum (x : Finset V) : (∑ j, spin x j * w j) = ∑ j ∈ t, spin x j * w j := by
      change (∑ j ∈ s, _) = _
      rw [hs,sum_insert hn,hi,mul_zero,zero_add]
    have hflip (x : Finset V) : (∑ j ∈ t, spin (insert i x) j * w j) = ∑ j ∈ t, spin x j * w j :=
      sum_congr rfl fun j hj => by simp [spin,ne_of_mem_of_not_mem hj hn]
    have hw : (∑ j, |w j|) = ∑ j ∈ t, |w j| := by
      change (∑ j ∈ s, _) = _
      rw [hs,sum_insert hn,hi,abs_zero,zero_add]
    simp_rw [hsum,hw]
    rw [hs,sum_powerset_insert hn,card_powerset,card_insert_of_notMem hn,pow_succ]
    simp_rw [hflip]
    have ht' : t.card ≤ Fintype.card V := card_le_univ _
    have hh := (row_odd ht w).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr ht')) (by positivity))
    rw [card_powerset] at hh
    push_cast at hh ⊢
    linarith only [hh]
  · have h := row_odd (s := s) (m := m) (by omega) w
    rwa [hcard] at h

#print axioms row_bound
end Certificate