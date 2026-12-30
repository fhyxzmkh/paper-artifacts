import CountableIID

set_option autoImplicit false
noncomputable section
namespace Preprint.Lattice

def width (r : ℕ) : ℝ := 2*r + 1
def box (r : ℕ) (k : ℤ) : ℝ := if k.natAbs ≤ r then 1 else 0
abbrev Point (T : ℕ) := Fin T → ℤ
variable {T : ℕ}

def rad (z : Point T) : ℕ := Finset.univ.sup (fun i => (z i).natAbs)

theorem cube (r : ℕ) (z : Point T) :
    iid (box r) z = if rad z ≤ r then 1 else 0 := by
  simp only [rad, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  split
  next h => simp [iid,box,h]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [box, hi.not_ge])

theorem boxMass (r : ℕ) : HasSum (box r) (width r) := by
  let s := Finset.Icc (-(r:ℤ)) r
  have h : ∀ k ∉ s, box r k = 0 := by
    intro k hk
    simp only [s, Finset.mem_Icc] at hk
    unfold box
    split <;> first | rfl | omega
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℤ) h using 1
  rw [Finset.sum_congr (s₂:=s) (g:=fun _ => (1:ℝ)) rfl (by
    intro k hk
    simp only [s, Finset.mem_Icc] at hk
    unfold box
    split <;> first | rfl | omega)]
  simp [s, width, Int.card_Icc, show ((r:ℤ)+1 + (r:ℤ)).toNat = 2*r+1 by omega]

theorem boxSecond (r : ℕ) :
    HasSum (fun k : ℤ => box r k * (k:ℝ)^2) (width r * ((r:ℝ)*(r+1)/3)) := by
  induction r with
  | zero =>
    have h : (fun k : ℤ => box 0 k * (k:ℝ)^2) = fun _ => 0 := by
      funext k
      by_cases hk : k = 0 <;> simp [box,hk]
    rw [h]
    simp
  | succ r ih =>
    convert (ih.add (hasSum_ite_eq ((r:ℤ)+1) (((r:ℝ)+1)^2))).add
      (hasSum_ite_eq (-((r:ℤ)+1)) (((r:ℝ)+1)^2)) using 1
    · funext k
      by_cases hp : k = (r:ℤ)+1
      · subst k
        unfold box
        split_ifs <;> first | omega | push_cast; ring
      by_cases hn : k = -((r:ℤ)+1)
      · subst k
        unfold box
        split_ifs <;> first | omega | push_cast; ring
      unfold box
      split_ifs <;> first | omega | ring
    · unfold width
      push_cast
      ring

def A (m : ℕ) (q : ℝ) : ℝ := ∑' r : ℕ, width r ^ m * q^r
variable {q : ℝ}

theorem series (m : ℕ) (h : 0 < q) (l : q < 1) :
    HasSum (fun r : ℕ => width r ^ m * q^r) (A m q) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one m (show ‖q‖ < 1 by
    rwa [Real.norm_eq_abs,abs_of_pos h])
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ ((ht.add (hasSum_geometric_of_lt_one h.le l).summable).mul_left ((3:ℝ)^m))
  · intro r
    unfold width
    positivity
  · intro r
    rw [← add_one_mul, ← mul_assoc]
    gcongr
    by_cases hr : r = 0
    · subst r
      simp only [width, Nat.cast_zero, mul_zero, zero_add, one_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [show (0:ℝ) ≤ 0^m by positivity])
    · calc
        _ ≤ ((3:ℝ)*r)^m := by
          have : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
          unfold width
          gcongr
          linarith
        _ ≤ _ := by rw [mul_pow]; gcongr; linarith

theorem Apos (m : ℕ) (h : 0 < q) (l : q < 1) : 0 < A m q := by
  apply (series m h l).summable.tsum_pos
  · intro r
    unfold width
    positivity
  · exact (show 0 < width 0 ^ m * q^0 by simp [width])
end Preprint.Lattice
