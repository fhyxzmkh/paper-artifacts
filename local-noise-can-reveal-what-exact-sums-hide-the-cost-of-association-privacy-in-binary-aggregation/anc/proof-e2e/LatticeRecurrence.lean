import IntegerCube
import Mathlib.Analysis.Calculus.SmoothSeries
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Preprint.Lattice
variable {q : ℝ}

def B (m : ℕ) (x : ℝ) := (1-x)^(m+1) * A m x
theorem initial (hq : 0 < q) (hl : q < 1) : B 0 q = 1 := by
  have h : A 0 q = (1-q)⁻¹ := by
    apply HasSum.unique (series 0 hq hl)
    simpa using hasSum_geometric_of_lt_one hq.le hl
  simp [B,h,show 1-q ≠ 0 by linarith]

theorem derivativeA (m : ℕ) (hq : 0 < q) (hl : q < 1) :
    HasDerivAt (A m) ((A (m+1) q - A m q) / (2*q)) q := by
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  let f := fun (r : ℕ) (y : ℝ) => width r ^ m * y^r
  let d := fun (r : ℕ) (y : ℝ) =>
    (width r ^ (m+1) * y^r - width r ^ m * y^r)/(2*y)
  let I := Set.Ioo (q/2) b
  have hI : q ∈ I := ⟨by linarith,hb⟩
  have df (r : ℕ) (y : ℝ) (hy : y ∈ I) : HasDerivAt (f r) (d r y) y := by
    have hy' : 0 < y := lt_trans (by positivity) hy.1
    convert (hasDerivAt_pow r y).const_mul (width r^m) using 1
    unfold d width
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  have hd (r : ℕ) (y : ℝ) (hy : y ∈ I) : ‖d r y‖ ≤ width r ^ (m+1) * b^r / q := by
    have hy' : 0 < y := lt_trans (by positivity) hy.1
    have hpos : 0 ≤ width r ^ m * y^r := by unfold width; positivity
    have hle : width r ^ m * y^r ≤ width r ^ (m+1) * y^r := by
      rw [pow_succ, mul_right_comm]
      exact le_mul_of_one_le_right hpos (by unfold width; linarith [Nat.cast_nonneg (α:=ℝ) r])
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d r y from
      div_nonneg (sub_nonneg.mpr hle) (by positivity))]
    unfold d
    apply le_trans (div_le_div_of_nonneg_right (sub_le_self _ hpos) (by positivity))
    have h1 : q ≤ 2*y := by linarith [hy.1]
    have h2 := hy.2.le
    unfold width
    have hb0 := hq.trans hb
    gcongr
  have ht := hasDerivAt_tsum_of_isPreconnected
    ((series (m+1) (hq.trans hb) hb').div_const q).summable isOpen_Ioo isPreconnected_Ioo df hd
    hI (series m hq hl).summable hI
  have hh : HasSum (fun r => d r q) ((A (m+1) q - A m q)/(2*q)) :=
    ((series (m+1) hq hl).sub (series m hq hl)).div_const _
  rwa [hh.tsum_eq] at ht

theorem recurrence (m : ℕ) (hq : 0 < q) (hl : q < 1) :
    B (m+1) q = (1+(2*m+1)*q)*B m q + 2*q*(1-q)*deriv (B m) q := by
  have hb := (((hasDerivAt_id' q).const_sub 1).pow (m+1)).mul (derivativeA m hq hl)
  change HasDerivAt (B m) _ q at hb
  rw [hb.deriv]
  unfold B
  simp only [Pi.pow_apply]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem contribution (m i : ℕ) (hi : i ≤ m) :
    0 ≤ (2*(m:ℝ)+1-2*i) ∧
    (1+(2*m+1)*q)*q^i + 2*q*(1-q)*((i:ℝ)*q^(i-1)) =
      (2*i+1)*q^i + (2*m+1-2*i)*q^(i+1) := by
  constructor
  · have : (i:ℝ) ≤ m := by exact_mod_cast hi
    linarith
  · cases i <;> simp only [Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_add,Nat.cast_one] <;> ring
end Preprint.Lattice
