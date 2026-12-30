import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

def cyclicConvolution {R : Type*} [Semiring R] (a b : ZMod N → R) (i : ZMod N) : R :=
  ∑ j, a j * b (i-j)

theorem sum_cyclicConvolution {R : Type*} [Semiring R] (a b : ZMod N → R) :
    ∑ i, cyclicConvolution a b i = (∑ i, a i) * ∑ i, b i := by
  simp only [cyclicConvolution]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun i => ?_
  rfl

def packCyclicDigits (B : ℕ) (a : ZMod N → ℕ) : ℕ :=
  ∑ i, a i * B^i.val

theorem packCyclicDigits_le (B : ℕ) (hB : 1 ≤ B) (a : ZMod N → ℕ) :
    packCyclicDigits B a ≤ (∑ i, a i) * B^(N-1) := by
  rw [packCyclicDigits, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  exact pow_le_pow_right₀ hB (Nat.le_pred_of_lt (ZMod.val_lt i))

theorem packCyclicDigits_lt (B : ℕ) (hB : 1 < B) (a : ZMod N → ℕ)
    (ha : ∑ i, a i < B-1) : packCyclicDigits B a < B^N-1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow : 0 < B^(N-1) := pow_pos (by omega) _
  have he : B^N = B^(N-1)*B := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hl := packCyclicDigits_le B hB.le a
  have hm := Nat.mul_le_mul_right (B^(N-1)) (show (∑ i, a i)+2 ≤ B by omega)
  rw [Nat.add_mul, Nat.mul_comm B] at hm
  omega

theorem packCyclicDigits_convolution_mod (B : ℕ) (hB : 1 < B) (a b : ZMod N → ℕ)
    (hMass : (∑ i, a i)*(∑ i, b i) < B-1) :
    (packCyclicDigits B a * packCyclicDigits B b) % (B^N-1) =
      packCyclicDigits B (cyclicConvolution a b) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hM : 0 < B^N-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hB hN.ne')
  let _ : NeZero (B^N-1) := ⟨hM.ne'⟩
  let r : ZMod (B^N-1) := B
  have hroot : r^N = 1 := by
    have h : B^N = (B^N-1)+1 := by omega
    dsimp only [r]
    rw [← Nat.cast_pow, h, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  have hpow (i j : ZMod N) : r^(i+j).val = r^i.val*r^j.val := by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.mod_add_div (i.val+j.val) N]
    rw [pow_add, pow_mul, hroot, one_pow, mul_one]
  have inZMod :
      (↑(packCyclicDigits B a * packCyclicDigits B b) : ZMod (B^N-1)) =
        ↑(packCyclicDigits B (cyclicConvolution a b)) := by
    simp only [packCyclicDigits, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, cyclicConvolution]
    change (∑ i, (a i : ZMod (B^N-1))*r^i.val)*(∑ i, (b i : ZMod (B^N-1))*r^i.val) =
      ∑ i, (∑ j, (a j : ZMod (B^N-1))*(b (i-j) : ZMod (B^N-1)))*r^i.val
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
    change (a i : ZMod (B^N-1))*r^i.val*((b j : ZMod (B^N-1))*r^j.val) =
      (a i : ZMod (B^N-1))*(b (i+j-i) : ZMod (B^N-1))*r^(i+j).val
    simp only [add_sub_cancel_left, hpow]
    ring
  have h := congrArg ZMod.val inZMod
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt
    (packCyclicDigits_lt B hB _ ((sum_cyclicConvolution a b).trans_lt hMass))] using h

theorem packCyclicDigits_div_mod (B : ℕ) (hB : 1 < B) (a : ZMod N → ℕ)
    (hMass : ∑ i, a i < B) (k : ZMod N) :
    (packCyclicDigits B a / B^k.val) % B = a k := by
  let low := Finset.univ.filter (fun i : ZMod N => i.val < k.val)
  let high := Finset.univ.filter (fun i : ZMod N => k.val < i.val)
  let f := fun i : ZMod N => a i * B^i.val
  have hrest : (Finset.univ.erase k : Finset (ZMod N)) = low ∪ high := by
    ext i
    simp only [low, high, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_filter, true_and, ← (ZMod.val_injective N).ne_iff]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt (Ne.symm ∘ ne_of_lt)⟩
  have hdisj : Disjoint low high := Finset.disjoint_left.mpr fun i hi hj =>
    (Nat.not_lt_of_ge (Finset.mem_filter.1 hi).2.le) (Finset.mem_filter.1 hj).2
  have hsplit : packCyclicDigits B a = (∑ i ∈ low, f i) + (f k + ∑ i ∈ high, f i) := by
    rw [packCyclicDigits, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), hrest,
      Finset.sum_union hdisj]
    simp only [f]
    omega
  have hlo : (∑ i ∈ low, f i) < B^k.val := by
    by_cases hk : k.val = 0
    · have he : low = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi =>
        (Nat.not_lt_zero i.val) (by simpa only [hk] using (Finset.mem_filter.1 hi).2)
      simp [he, hk]
    · have he : k.val = (k.val-1)+1 := by omega
      have hL : (∑ i ∈ low, f i) ≤ (∑ i, a i) * B^(k.val-1) := by
        rw [Finset.sum_mul]
        calc
          _ ≤ ∑ i ∈ low, a i * B^(k.val-1) := Finset.sum_le_sum fun i hi =>
            Nat.mul_le_mul_left _ (pow_le_pow_right₀ hB.le
              (Nat.le_pred_of_lt (Finset.mem_filter.1 hi).2))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
      have hprod := Nat.mul_lt_mul_of_pos_right hMass (pow_pos (by omega : 0 < B) (k.val-1))
      rw [Nat.mul_comm B, ← pow_succ, ← he] at hprod
      exact hL.trans_lt hprod
  have hhi : B^(k.val+1) ∣ ∑ i ∈ high, f i := by
    refine Finset.dvd_sum fun i hi => ?_
    exact dvd_mul_of_dvd_right (pow_dvd_pow B (Finset.mem_filter.1 hi).2) _
  obtain ⟨c,hc⟩ := hhi
  have hp : 0 < B^k.val := pow_pos (by omega) _
  have hK : a k < B := (Finset.single_le_sum (f := a) (by simp) (Finset.mem_univ k)).trans_lt hMass
  rw [hsplit, hc, pow_succ, show f k = B^k.val * a k by exact Nat.mul_comm _ _,
    mul_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hK]

end Paper
