import Mathlib.Data.Int.Interval
import Swap
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
set_option maxHeartbeats 800000
noncomputable section
namespace Dropout
variable {α : Type} [Fintype α] [DecidableEq α]
local notation "P" => Equiv.Perm α

/-- The assignment after exchanging the two clients has the uniform law.
    The observed slot remains the original occupied one. -/
theorem exchange_uniform (f : P → α → ℝ) (i j : α) :
    (∑ σ : P, f (σ * Equiv.swap i j) (σ i)) = ∑ σ : P, f σ (σ j) := by
  simpa [Equiv.Perm.mul_apply] using
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j : P)) (fun σ : P => f σ (σ j))

def exchangeDiff (f : P → α → ℝ) (σ : P) (i j : α) :=
  f (σ * Equiv.swap i j) (σ i) - f σ (σ i)

/-- No independence of order statistics or of the observed count is used. -/
theorem exchange_total (S : Finset α) (f : P → α → ℝ) :
    (∑ σ : P, ∑ j ∈ Sᶜ, ∑ i ∈ S, exchangeDiff f σ i j) =
    (S.card:ℝ) * (∑ σ : P, ∑ x, f σ x) -
    (Fintype.card α:ℝ) * (∑ σ : P, ∑ i ∈ S, f σ (σ i)) := by
  let F := fun i => ∑ σ : P, f σ (σ i)
  have e (i j : α) : ∑ σ : P, exchangeDiff f σ i j = F j - F i := by
    unfold exchangeDiff F
    rw [sum_sub_distrib,exchange_uniform]
  have h : (∑ x, F x) = ∑ σ : P, ∑ x, f σ x := by
    unfold F
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => Equiv.sum_comp σ (f σ)
  have h' : (∑ i ∈ S, F i) = ∑ σ : P, ∑ i ∈ S, f σ (σ i) := sum_comm
  rw [← h, ← h', sum_comm]
  have h1 (j : α) : (∑ σ : P, ∑ i ∈ S, exchangeDiff f σ i j) =
      S.card * F j - ∑ i ∈ S, F i := by
    rw [sum_comm]
    simp_rw [e]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp_rw [h1]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      ← sum_add_sum_compl S F,card_compl,Nat.cast_sub (card_le_univ S)]
  ring

omit [Fintype α] in
theorem exchange_jump_bound (S : Finset α) (f : P → α → ℝ) (σ : P) (j : α)
    (R : α → ℤ) (k : ℤ) (w : α → ℤ)
    (hr : Set.InjOn R ↑S) (hw : ∀ i ∈ S, w i = 0 ∨ w i = 1)
    (id : ∀ i ∈ S, 2*exchangeDiff f σ i j = (jump (R i) k (w i) : ℝ)) :
    |∑ i ∈ S, exchangeDiff f σ i j| ≤ 1/2 := by
  classical
  let u := fun r => if ∃ i ∈ S, R i = r ∧ w i = 1 then (1:ℤ) else 0
  have hu (i : α) (hi : i ∈ S) : u (R i) = w i := by
    unfold u
    split
    · rename_i h
      obtain ⟨a,ha,h1,h2⟩ := h
      have ha' := hr ha hi h1
      subst a
      exact h2.symm
    · rename_i h
      exact ((hw i hi).resolve_right (fun e => h ⟨i,hi,rfl,e⟩)).symm
  have h := all_ranks (S.image R) k u (fun r => by unfold u; split <;> simp)
  rw [sum_image hr] at h
  have hd : 2*(∑ i ∈ S, exchangeDiff f σ i j) =
      ((∑ i ∈ S, jump (R i) k (u (R i)) : ℤ) : ℝ) := by
    rw [mul_sum,Int.cast_sum]
    exact sum_congr rfl fun i hi => by rw [hu i hi,id i hi]
  have h2 : |2*(∑ i ∈ S, exchangeDiff f σ i j)| ≤ (1:ℝ) := by
    rw [hd]
    exact_mod_cast h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  linarith



/-- Unnormalised bias numerator at fixed cutoffs. The two inner sums
    represent n times the midpoint and the count, respectively. -/
theorem exchange_bias (S : Finset α) (f : P → α → ℝ)
    (h : ∀ σ : P, ∀ j ∈ Sᶜ, |∑ i ∈ S, exchangeDiff f σ i j| ≤ 1/2) :
    |(S.card:ℝ) * (∑ σ : P, ∑ x, f σ x) -
      (Fintype.card α:ℝ) * (∑ σ : P, ∑ i ∈ S, f σ (σ i))| ≤
      (Fintype.card P:ℝ) * ((Fintype.card α:ℝ)-S.card) / 2 := by
  rw [← exchange_total]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : P, ∑ _j ∈ Sᶜ, (1:ℝ)/2 :=
      sum_le_sum fun σ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h σ))
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_compl,Nat.cast_sub (card_le_univ S)]
      ring

def hits (S : Finset α) (σ : P) (u : α → α → ℤ) : ℤ :=
  ∑ i ∈ S, u i (σ i)

omit [Fintype α] in
theorem exchange_hits (S : Finset α) (σ : P) (u : α → α → ℤ)
    (i j : α) (hi : i ∈ S) (hj : j ∉ S) :
    hits S (σ * Equiv.swap i j) u = hits S σ u - u i (σ i) + u i (σ j) := by
  unfold hits
  have h (x : α) (hx : x ∈ S.erase i) :
      u x ((σ * Equiv.swap i j) x) = u x (σ x) := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hx
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne h1 (by rintro rfl; contradiction)]
  rw [← add_sum_erase _ _ hi,← add_sum_erase S (fun x => u x (σ x)) hi,
    sum_congr rfl h,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  ring

def posRank (S : Finset α) (z : α → ℤ) (σ : P) (x : α) :=
  hits S σ (fun _ a => if z a ≤ z x then 1 else 0)

def beforeRank (S : Finset α) (z : α → ℤ) (σ : P) (x : α) :=
  hits S σ (fun _ a => if z a < z x then 1 else 0)

def votes (S : Finset α) (z c : α → ℤ) (σ : P) :=
  hits S σ (fun i a => if z a ≤ c i then 1 else 0)

def slotWeight (S : Finset α) (z c : α → ℤ) (σ : P) (x : α) : ℝ :=
  (((if beforeRank S z σ x < votes S z c σ then (1:ℤ) else 0) +
    (if posRank S z σ x ≤ votes S z c σ then 1 else 0) : ℤ) : ℝ)/2

omit [Fintype α] in
theorem before_eq (S : Finset α) (z : α → ℤ) (hz : Function.Injective z)
    (σ : P) (i : α) (hi : i ∈ S) :
    beforeRank S z σ (σ i) = posRank S z σ (σ i)-1 := by
  unfold posRank beforeRank hits
  have h (x : α) (hx : x ∈ S.erase i) :
      (if z (σ x) < z (σ i) then (1:ℤ) else 0) =
      (if z (σ x) ≤ z (σ i) then 1 else 0) := by
    have ne := (hz.comp σ.injective).ne (mem_erase.mp hx).1
    simp only [Function.comp_apply] at ne
    split_ifs <;> omega
  rw [← add_sum_erase _ _ hi,← add_sum_erase S (fun x =>
    if z (σ x) ≤ z (σ i) then (1:ℤ) else 0) hi,sum_congr rfl h]
  simp

omit [Fintype α] in
theorem ranks_injective (S : Finset α) (z : α → ℤ) (hz : Function.Injective z)
    (σ : P) : Set.InjOn (fun i => posRank S z σ (σ i)) ↑S := by
  have strict (i j : α) (hj : j ∈ S) (hij : z (σ i) < z (σ j)) :
      posRank S z σ (σ i) < posRank S z σ (σ j) := by
    have h : posRank S z σ (σ i) ≤ beforeRank S z σ (σ j) := by
      unfold posRank beforeRank hits
      exact sum_le_sum fun x _ => by dsimp only; split_ifs <;> omega
    rw [before_eq S z hz σ j hj] at h
    omega
  intro i hi j hj eq
  change posRank S z σ (σ i) = posRank S z σ (σ j) at eq
  rcases lt_trichotomy (z (σ i)) (z (σ j)) with h|h|h
  · exact False.elim ((strict i j hj h).ne eq)
  · exact σ.injective (hz h)
  · exact False.elim ((strict j i hi h).ne eq.symm)

omit [Fintype α] in
theorem actual_jump (S : Finset α) (z c : α → ℤ) (hz : Function.Injective z)
    (σ : P) (i j : α) (hi : i ∈ S) (hj : j ∉ S) :
    2*exchangeDiff (slotWeight S z c) σ i j =
    (jump (posRank S z σ (σ i)) (votes S z c σ) (shift (z (σ i)) (z (σ j)) (c i)) : ℝ) := by
  have e := before_eq S z hz σ i hi
  have ne : z (σ j) ≠ z (σ i) :=
    fun eq => hj ((σ.injective (hz eq)).symm ▸ hi)
  have hb := exchange_hits S σ (fun _ a => if z a < z (σ i) then 1 else 0) i j hi hj
  have ha := exchange_hits S σ (fun _ a => if z a ≤ z (σ i) then 1 else 0) i j hi hj
  have hc := exchange_hits S σ (fun x a => if z a ≤ c x then 1 else 0) i j hi hj
  unfold exchangeDiff slotWeight
  unfold beforeRank posRank votes at *
  rw [hb,ha,hc]
  generalize hits S σ (fun _ a => if z a < z (σ i) then 1 else 0) = b at *
  generalize hits S σ (fun _ a => if z a ≤ z (σ i) then 1 else 0) = r at *
  generalize hits S σ (fun x a => if z a ≤ c x then 1 else 0) = k at *
  let u := if z (σ j) < z (σ i) then (1:ℤ) else 0
  let v := if z (σ i) ≤ c i then (1:ℤ) else 0
  let y := if z (σ j) ≤ c i then (1:ℤ) else 0
  have hh : (if z (σ j) ≤ z (σ i) then (1:ℤ) else 0) = u := by
    unfold u
    split_ifs <;> omega
  simp only [jump,shift,hh,lt_self_iff_false,ite_false,le_refl,ite_true]
  have e0 : b < k ↔ r ≤ k := by omega
  have e1 : b - 0 + u < k - v + y ↔ r-1+(u-(y-v)) < k := by omega
  have e2 : r - 1 + u ≤ k - v + y ↔ r-1+(u-(y-v)) ≤ k := by omega
  dsimp only [u,v,y] at e1 e2 ⊢
  simp only [e0,e1,e2]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

theorem actual_exchange_bias (S : Finset α) (z c : α → ℤ) (hz : Function.Injective z) :
    |(S.card:ℝ) * (∑ σ : P, ∑ x, slotWeight S z c σ x) -
      (Fintype.card α:ℝ) * (∑ σ : P, ∑ i ∈ S, slotWeight S z c σ (σ i))| ≤
      (Fintype.card P:ℝ) * ((Fintype.card α:ℝ)-S.card) / 2 := by
  apply exchange_bias
  intro σ j hj
  exact exchange_jump_bound S _ σ j _ (votes S z c σ)
    (fun i => shift (z (σ i)) (z (σ j)) (c i))
    (ranks_injective S z hz σ) (fun _ _ => swap_monotone _ _ _)
    (fun i hi => actual_jump S z c hz σ i j hi (mem_compl.mp hj))


omit [Fintype α] in
theorem occupied_sum (S : Finset α) (z c : α → ℤ) (hz : Function.Injective z)
    (σ : P) :
    (∑ i ∈ S, slotWeight S z c σ (σ i)) = (votes S z c σ : ℝ) := by
  let R := fun i => posRank S z σ (σ i)
  let K := votes S z c σ
  have hK : 0 ≤ K ∧ K ≤ S.card := by
    unfold K votes hits
    rw [sum_boole]
    exact ⟨by positivity,by exact_mod_cast card_filter_le _ _⟩
  have hr : S.image R = Icc (1:ℤ) S.card := by
    apply eq_of_subset_of_card_le
    · intro r h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      apply mem_Icc.mpr
      unfold R posRank hits
      rw [sum_boole]
      have h1 : 0 < (S.filter (fun x => z (σ x) ≤ z (σ i))).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
      exact ⟨by omega, by exact_mod_cast card_filter_le _ _⟩
    · rw [card_image_iff.mpr (ranks_injective S z hz σ),Int.card_Icc]
      omega
  have hf : (Icc (1:ℤ) S.card).filter (fun i => i ≤ K) = Icc 1 K := by
    ext x
    simp only [mem_filter,mem_Icc]
    omega
  calc
    _ = ∑ i ∈ S, (if R i ≤ K then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro i hi
      have h : beforeRank S z σ (σ i) < K ↔ R i ≤ K := by
        rw [before_eq S z hz σ i hi]
        unfold R
        omega
      unfold slotWeight
      change (((if beforeRank S z σ (σ i) < K then (1:ℤ) else 0) +
        (if R i ≤ K then 1 else 0) : ℤ) : ℝ)/2 = _
      simp only [h]
      split <;> norm_num
    _ = ∑ r ∈ S.image R, if r ≤ K then (1:ℝ) else 0 :=
      (sum_image (f:=fun r => if r ≤ K then (1:ℝ) else 0)
        (ranks_injective S z hz σ)).symm
    _ = _ := by
      rw [hr,sum_boole,hf,Int.card_Icc]
      change _ = (K:ℝ)
      have he : ((K+1-1).toNat:ℤ) = K := by omega
      exact_mod_cast he


def fixedMidpoint (S : Finset α) (z c : α → ℤ) :=
  (∑ σ : P, ∑ x, slotWeight S z c σ x) /
   ((Fintype.card P:ℝ)*Fintype.card α)

def fixedFraction (S : Finset α) (z c : α → ℤ) :=
  (∑ σ : P, (votes S z c σ : ℝ)) / ((Fintype.card P:ℝ)*S.card)

theorem fixed_bias (S : Finset α) (hS : S.Nonempty) (z c : α → ℤ)
    (hz : Function.Injective z) :
    |fixedMidpoint S z c - fixedFraction S z c| ≤
       (1-(S.card:ℝ)/Fintype.card α)/(2*S.card) := by
  have hp : 0 < (Fintype.card P:ℝ) := by positivity
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hn : 0 < (Fintype.card α:ℝ) :=
    hs.trans_le (by exact_mod_cast card_le_univ S)
  have h := actual_exchange_bias S z c hz
  simp_rw [occupied_sum S z c hz] at h
  let R := (Fintype.card P:ℝ)*Fintype.card α*S.card
  have hr : 0 < R := by unfold R; positivity
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr]
  have eq : R * (fixedMidpoint S z c - fixedFraction S z c) =
      S.card * (∑ σ : P, ∑ x, slotWeight S z c σ x) -
      (Fintype.card α:ℝ) * (∑ σ : P, (votes S z c σ : ℝ)) := by
    unfold R fixedMidpoint fixedFraction
    field_simp
  rw [eq]
  apply h.trans
  unfold R
  field_simp
  exact le_rfl

end Dropout

#print axioms Dropout.exchange_uniform
#print axioms Dropout.exchange_total
#print axioms Dropout.exchange_jump_bound
#print axioms Dropout.exchange_bias
#print axioms Dropout.exchange_hits
#print axioms Dropout.before_eq
#print axioms Dropout.ranks_injective
#print axioms Dropout.actual_jump
#print axioms Dropout.actual_exchange_bias
#print axioms Dropout.occupied_sum
#print axioms Dropout.fixed_bias
