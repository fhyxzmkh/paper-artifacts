import ResidualTest
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1600000

def hit (r i : ℕ) : ℝ := if i = r then 1 else 0

theorem tilt_linear (p t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) (n : ℕ)
    (g : ℕ → ℕ → ℝ)
    (he : ∀ i ≤ xs.length, h i = ∑ r ∈ range n, g r i * h r) :
    tilted p t xs h = ∑ r ∈ range n, tilted p t xs (g r) * h r := by
  suffices ∀ f : ℕ → ℝ, ∀ u : ℕ → ℕ → ℝ,
      (∀ i ≤ xs.length, f i = ∑ r ∈ range n, u r i * h r) →
      tilted p t xs f = ∑ r ∈ range n, tilted p t xs (u r) * h r from this h g he
  clear he
  induction xs with
  | nil =>
    intro f u hf
    exact hf 0 le_rfl
  | cons z xs ih =>
    intro f u hf
    rw [tilted,ih (fun i => f (i+1)) (fun r i => u r (i+1))
      (fun i h => hf _ (Nat.succ_le_succ h)),ih f u (fun i h => hf i (by simp; omega)),
      mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [tilted]
    ring

theorem tilt_table (p t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :
    (∑ r ∈ range (xs.length+1), tilted p t xs (hit r)*h r) = tilted p t xs h := by
  symm
  apply tilt_linear
  intro i hi
  simp [hit,ite_mul,mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem tilt_one (p t : ℝ) (xs : List ℝ) :
    tilted p t xs (fun _ => 1) = 1 := by
  induction xs with
  | nil => rfl
  | cons z xs ih => rw [tilted,ih]; ring

theorem tilt_nonneg (p t : ℝ) (xs : List ℝ)
    (hv : ∀ z ∈ xs, p-t*z ∈ Set.Icc (0:ℝ) 1)
    (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ tilted p t xs h := by
  induction xs generalizing h with
  | nil => exact hh 0
  | cons z xs ih =>
    have hb := hv z (by simp)
    have hc := fun a (ha : a ∈ xs) => hv a (by simp [ha])
    exact add_nonneg
      (mul_nonneg hb.1 (ih hc _ (fun i => hh (i+1))))
      (mul_nonneg (sub_nonneg.mpr hb.2) (ih hc h hh))

theorem tilt_continuous (t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :
    Continuous (fun p => tilted p t xs h) := by
  induction xs generalizing h with
  | nil => exact continuous_const
  | cons z xs ih =>
    simp only [tilted]
    exact ((continuous_id'.sub continuous_const).mul (ih _)).add
      ((continuous_const.sub (continuous_id'.sub continuous_const)).mul (ih _))

theorem bern_atom_nonneg (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (m r : ℕ) :
    0 ≤ bern p m (hit r) := by
  have h := tilt_nonneg p 0 (List.replicate m (0:ℝ)) (fun _ _ => by simpa using hp)
    (hit r) (fun i => by unfold hit; split <;> norm_num)
  simpa [at_zero] using h

theorem bern_table (p : ℝ) (m : ℕ) (h : ℕ → ℝ) :
    (∑ r ∈ range (m+1), bern p m (hit r)*h r) = bern p m h := by
  simpa only [at_zero,List.length_replicate] using
    tilt_table p 0 (List.replicate m (0:ℝ)) h

theorem bern_tail (n : ℕ) (h : ℕ → ℝ) :
    bern 0 n h = h 0 ∧ bern 1 n h = h n := by
  induction n generalizing h with
  | zero => simp [bern]
  | succ n ih => simp [bern,(ih _).1,(ih _).2]

theorem uniform_count (m r : ℕ) (hr : r ≤ m) :
    (∫ p in (0:ℝ)..1, bern p m (hit r)) = 1/((m:ℝ)+1) := by
  let f := fun i : ℕ => if r < i then (1:ℝ) else 0
  have he (p : ℝ) : deltaH p (m+1) f = bern p m (hit r) := by
    suffices ∀ n j : ℕ, bern p n (fun i => f (i+j+1)) - bern p n (fun i => f (i+j)) =
        bern p n (fun i => hit r (i+j)) by
      simpa [deltaH] using this m 0
    intro n
    induction n with
    | zero =>
      intro j
      simp only [bern,zero_add,f,hit]
      split_ifs <;> first | omega | norm_num
    | succ n ih =>
      intro j
      simp only [bern,show ∀ i : ℕ, i+1+j=i+(j+1) from fun i => by omega]
      rw [← ih (j+1),← ih j]
      ring
  have hd (p : ℝ) : HasDerivAt (fun x => bern x (m+1) f)
      (((m:ℝ)+1)*bern p m (hit r)) p := by
    simpa only [he,Nat.cast_add_one] using bern_derivative p (m+1) f
  have hc := (continuous_const (y:=((m:ℝ)+1))).mul (bern_continuous m (hit r))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ => hd p) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,(bern_tail _ _).1,(bern_tail _ _).2] at hh
  simp [f,Nat.lt_succ_of_le hr] at hh
  rw [eq_div_iff (by positivity : (m:ℝ)+1 ≠ 0),mul_comm]
  exact hh

end Dropout

#print axioms Dropout.tilt_linear
#print axioms Dropout.tilt_table
#print axioms Dropout.tilt_one
#print axioms Dropout.tilt_nonneg
#print axioms Dropout.tilt_continuous
#print axioms Dropout.bern_atom_nonneg
#print axioms Dropout.bern_table
#print axioms Dropout.bern_tail
#print axioms Dropout.uniform_count
