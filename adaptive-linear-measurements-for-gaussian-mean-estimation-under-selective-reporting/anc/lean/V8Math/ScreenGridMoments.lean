import V8Math.ScreenGridBinomial
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4000
namespace V8.RealModel
namespace ScreenGrid

def momentScale : ℕ := 10^38

structure MomentRange where
  lower : ℤ
  upper : ℤ
  deriving DecidableEq

def MomentRange.Holds (a : MomentRange) (x : ℝ) : Prop :=
  (a.lower:ℝ) ≤ x*momentScale ∧ x*momentScale ≤ (a.upper:ℝ)

noncomputable def cappedMoment (n k j : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ((min k i:ℕ):ℝ)^j * Ranks.binWeight n i p

private theorem binomialWeights_total (n : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (n+1), Ranks.binWeight n i p) = 1 := by
  unfold Ranks.binWeight
  simpa only [add_sub_cancel, one_pow, mul_left_comm, mul_comm, mul_assoc] using
    (add_pow p (1-p) n).symm

private theorem deficit_eq {n k j : ℕ} (hk : k ≤ n+1) (p : ℝ) :
    cappedMoment n k j p = (k:ℝ)^j -
      ∑ i ∈ Finset.range k, ((k:ℝ)^j-(i:ℝ)^j)*Ranks.binWeight n i p := by
  have hsub : Finset.range k ⊆ Finset.range (n+1) := Finset.range_mono hk
  have hsmall : ∀ i ∈ Finset.range k,
      ((k:ℝ)^j-(i:ℝ)^j)*Ranks.binWeight n i p =
        ((k:ℝ)^j-((min k i:ℕ):ℝ)^j)*Ranks.binWeight n i p := by
    intro i hi
    rw [min_eq_right (Finset.mem_range.mp hi).le]
  have heq := Finset.sum_congr rfl hsmall
  rw [heq,Finset.sum_subset hsub (fun i _ h => by
    rw [min_eq_left (Nat.le_of_not_lt (fun hk => h (Finset.mem_range.mpr hk))),sub_self,zero_mul])]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, binomialWeights_total, mul_one, cappedMoment]
  ring

def excess (n k j num den : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let prev := excess n k j num den i
    let a := massRange n num den i
    let w := k^j-i^j
    (prev.1+w*a.lower, prev.2+w*a.upper)

theorem excess_sound {n k j num den : ℕ} (hp : num < den) (hk : k ≤ n+1)
    {v : ℕ} (hv : v ≤ k) :
    let e := excess n k j num den v
    let S := ∑ i ∈ Finset.range v, ((k:ℝ)^j-(i:ℝ)^j)*Ranks.binWeight n i ((num:ℝ)/den)
    (e.1:ℝ) ≤ S*precision ∧ S*precision ≤ (e.2:ℝ) := by
  induction v with
  | zero => simp [excess]
  | succ v ih =>
    have hj : v < k := Nat.lt_of_succ_le hv
    have hv' : v ≤ n := by omega
    have H := ih hj.le
    have M := massRange_sound hp hv'
    have hpw : v^j ≤ k^j := Nat.pow_le_pow_left hj.le _
    have hQ : 0 ≤ (k:ℝ)^j-(v:ℝ)^j := sub_nonneg.mpr (by exact_mod_cast hpw)
    simp only [excess,Finset.sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpw,Nat.cast_pow,add_mul]
    exact ⟨add_le_add H.1 (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left M.1 hQ),
      add_le_add H.2 (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left M.2 hQ)⟩

def cappRange (n k j num den : ℕ) : MomentRange :=
  let e := excess n k j num den k
  let target := (k^j*precision:ℕ)
  let lo := (target:ℤ)-e.2
  let hi := (target:ℤ)-e.1
  let divisor : ℤ := 10^76
  ⟨lo/divisor,-((-hi)/divisor)⟩

private theorem floor_int_le {n d : ℤ} (hd : 0 < d) :
    ((n/d:ℤ):ℝ) ≤ (n:ℝ)/d := by
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
  exact_mod_cast Int.ediv_mul_le n (ne_of_gt hd)

theorem cappRange_sound {n k j num den : ℕ} (hp : num < den) (hk : k ≤ n+1) :
    (cappRange n k j num den).Holds (cappedMoment n k j ((num:ℝ)/den)) := by
  let e := excess n k j num den k
  let p : ℝ := (num:ℝ)/den
  let x := cappedMoment n k j p
  let a := ∑ i ∈ Finset.range k, ((k:ℝ)^j-(i:ℝ)^j)*Ranks.binWeight n i p
  have h : (e.1:ℝ) ≤ a*precision ∧ a*precision ≤ (e.2:ℝ) := excess_sound hp hk le_rfl
  have he : x=(k:ℝ)^j-a := deficit_eq hk p
  let d : ℤ := 10^76
  have hd : 0 < d := by decide
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hPrecision : (precision:ℝ)=momentScale*d := by norm_num [precision,momentScale,d]
  let target := (k^j*precision:ℕ)
  let lo : ℤ := (target:ℤ)-e.2
  let hi : ℤ := (target:ℤ)-e.1
  have hL : (lo:ℝ) ≤ x*precision := by
    simp only [lo,target,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_mul,Nat.cast_pow,Nat.cast_mul]
    rw [he,sub_mul]
    exact sub_le_sub_left h.2 _
  have hU : x*precision ≤ (hi:ℝ) := by
    simp only [hi,target,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_mul,Nat.cast_pow,Nat.cast_mul]
    rw [he,sub_mul]
    exact sub_le_sub_left h.1 _
  change ((lo/d:ℤ):ℝ) ≤ x*momentScale ∧ x*momentScale ≤ ((-((-hi)/d):ℤ):ℝ)
  constructor
  · apply (floor_int_le hd).trans
    apply (div_le_iff₀ hdr).2
    rw [mul_assoc,← hPrecision]
    exact hL
  · rw [Int.cast_neg,le_neg]
    apply _root_.le_trans (floor_int_le hd)
    apply (div_le_iff₀ hdr).2
    rw [Int.cast_neg,neg_mul,mul_assoc,← hPrecision]
    exact neg_le_neg hU

end ScreenGrid
end V8.RealModel
