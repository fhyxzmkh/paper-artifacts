import UserDepth
import Mathlib.Tactic.LinearCombination
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Transfer
variable {T : ℕ} {σ : Domain}

def spend (B : Mat T) (a n : ℕ) : ℝ := win a n (fun i => energy (rows B i))

theorem spend_nn (B : Mat T) (a n : ℕ) : 0 ≤ spend B a n :=
  by unfold spend win; exact sum_nonneg fun _ _ => enn _

def reserve (L : Book σ T) (B : Mat T) (a n : ℕ) : ℝ :=
  spend B a n + n*(peak L a n : ℝ)^2

theorem reserve_nn (L : Book σ T) (B : Mat T) (a n : ℕ) :
    0 ≤ reserve L B a n := add_nonneg (spend_nn B _ _) (by positivity)

theorem level_bound (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (a b p : ℕ) (fit : a+4^p*b ≤ T) :
    ((p:ℝ)+1)^2 * (∑ i ∈ range (4^p), (b:ℝ)*(peak L (a+i*b) b:ℝ)^2) ≤
      4096 * reserve L B a (4^p*b) := by
  let H : ℝ := peak L a (4^p*b)
  let S := ∑ i ∈ range (4^p), (b:ℝ)*(peak L (a+i*b) b:ℝ)^2
  have nn : 0 ≤ S := sum_nonneg fun i _ => by positivity
  have lim : S ≤ (↑(4^p*b:ℕ):ℝ)*H^2 := by
    calc
      _ ≤ ∑ _ ∈ range (4^p), (b:ℝ)*H^2 := by
        apply sum_le_sum
        intro i hi
        have l := Nat.mul_le_mul_right b (mem_range.mp hi)
        rw [Nat.succ_mul] at l
        have q : (peak L (a+i*b) b:ℝ) ≤ H := by
          unfold H
          exact_mod_cast peak_le L (by omega : a ≤ a+i*b) (by omega : a+i*b+b ≤ a+4^p*b)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) (by positivity)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  have q := user_depth L B h ht a b p fit
  simp only [win,zero_add,mul_sum] at q
  have u : (p:ℝ)^2*S ≤ 1024*spend B a (4^p*b)+448*↑(4^p*b:ℕ)*H^2 := by
    simpa only [S,H,spend,win,mul_sum] using q
  change ((p:ℝ)+1)^2*S ≤ 4096*(spend B a (4^p*b)+↑(4^p*b:ℕ)*H^2)
  linarith [mul_nonneg (sq_nonneg ((p:ℝ)-1)) nn,spend_nn B a (4^p*b),
    show (0:ℝ) ≤ ↑(4^p*b:ℕ)*H^2 by positivity]

def feeAt (L : Book σ T) (f : ℕ → ℝ) (a b p : ℕ) : ℝ :=
  ∑ i ∈ range (4^p), (b:ℝ) * (peak L (a+i*b) b:ℝ) * f (a+i*b+b-1)

def pay (f : ℕ → ℝ) (a n : ℕ) : ℝ := n * (f (a+n-1))^2

theorem fee_bound (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (a b p : ℕ) (fit : a+4^p*b ≤ T) (f : ℕ → ℝ)
    (pos : ∀ t, 0 ≤ f t) (mono : Monotone f) :
    ((p:ℝ)+1) * feeAt L f a b p ≤
      64 * √(reserve L B a (4^p*b)) * √(pay f a (4^p*b)) := by
  have v := level_bound L B h ht a b p fit
  have u : ∑ i ∈ range (4^p), (b:ℝ)*f (a+i*b+b-1)^2 ≤ pay f a (4^p*b) := by
    calc
      _ ≤ ∑ _ ∈ range (4^p), (b:ℝ)*f (a+4^p*b-1)^2 := by
        apply sum_le_sum
        intro i hi
        have l := Nat.mul_le_mul_right b (mem_range.mp hi)
        rw [Nat.succ_mul] at l
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _) (mono (by omega)) 2)
          (by positivity)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,pay,Nat.cast_mul,mul_assoc]
  have posP : 0 ≤ pay f a (4^p*b) := by unfold pay; positivity
  have cs := Charges.trace_index (range (4^p)) (fun _ => (b:ℝ))
    (fun i => (peak L (a+i*b) b:ℝ)) (fun i => f (a+i*b+b-1)) (fun _ => by positivity)
    le_rfl u
  have r := mul_le_mul_of_nonneg_left cs (sq_nonneg ((p:ℝ)+1))
  have t := mul_le_mul_of_nonneg_right v posP
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,sq_sqrt (reserve_nn _ _ _ _),sq_sqrt posP]
  unfold feeAt
  linarith only [r,t]

def slab (L : Book σ T) (f : ℕ → ℝ) (a q : ℕ) : ℝ :=
  ∑ p ∈ range (q+1), 8 * (2 * √(depth T) * √((p:ℝ)+1)) * feeAt L f a (4^(q-p)) p

theorem slab_bound (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (a q : ℕ) (fit : a+4^q ≤ T) (f : ℕ → ℝ)
    (pos : ∀ t, 0 ≤ f t) (mono : Monotone f) :
    slab L f a q ≤ 2048 * depth T * √(reserve L B a (4^q)) * √(pay f a (4^q)) := by
  let R := √(reserve L B a (4^q))
  let U := √(pay f a (4^q))
  have l := (depth_spec ht).1
  have r : 0 ≤ R := sqrt_nonneg _
  have u : 0 ≤ U := sqrt_nonneg _
  have ql : (q:ℝ)+1 ≤ depth T := by
    have t : 2^q ≤ T := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) q).trans (by omega)
    unfold depth
    exact_mod_cast Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) t) 1
  have s := (Charges.inv_sum q).trans (by linarith [sqrt_le_sqrt ql] :
    2*√((q:ℝ)+1)-1 ≤ 2*√(depth T))
  calc
    _ ≤ ∑ p ∈ range (q+1), 1024 * √(depth T)*R*U*(1/√((p:ℝ)+1)) := by
      apply sum_le_sum
      intro p hp
      have pq := mem_range.mp hp
      have e : 4^p*4^(q-p)=(4:ℕ)^q := by rw [← pow_add,show p+(q-p)=q by omega]
      have v := fee_bound L B h ht a (4^(q-p)) p (by rwa [e]) f pos mono
      rw [e] at v
      rw [← mul_div_assoc,mul_one]
      apply (le_div_iff₀ (by positivity)).mpr
      have k := mul_le_mul_of_nonneg_left v (sqrt_nonneg (depth T))
      have d := sq_sqrt (show 0 ≤ (p:ℝ)+1 by positivity)
      unfold R U
      linear_combination
        16 * k + (16 * √(depth T) * feeAt L f a (4^(q-p)) p) * d
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 1024*√(depth T)*R*U)).trans
      change _ ≤ 2048*depth T*R*U
      exact le_of_eq (by linear_combination (2048*R*U) * sq_sqrt l.le)

theorem event_floor (L : Book σ T) (B : Mat T)
    (h : Tested L B) (ht : 0 < T) : (T:ℝ)*(depth T)^2 ≤ 16384*trace B := by
  have cap := diag_lower h
  let q := Nat.log 4 T
  have fit : 4^q ≤ T := Nat.pow_log_le_self _ ht.ne'
  have full : T < 4^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lt : Nat.log 2 T < 2*(q+1) := by
    apply Nat.lt_of_not_ge
    intro e
    have x := (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
      (Nat.pow_log_le_self 2 ht.ne')
    rw [pow_mul] at x
    exact full.not_ge x
  have d : depth T ≤ 2*((q:ℝ)+1) := by
    unfold depth
    exact_mod_cast (show Nat.log 2 T + 1 ≤ 2*(q+1) by omega)
  have de := (depth_spec ht).1
  by_cases eq : q = 0
  · rw [eq] at d
    norm_num at d
    have s := pow_le_pow_left₀ de.le d 2
    linarith [mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ T by positivity),
      Nat.cast_nonneg (α:=ℝ) T]
  have qp : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr eq
  have s := pow_le_pow_left₀ de.le (show depth T ≤ 4*(q:ℝ) by linarith) 2
  obtain ⟨A,c,e⟩ := singletons h
  have y : ∑ i, energy (A.Q i) ≤ (T:ℝ) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => e i)
  have x : ∑ i, energy (A.H i) = trace B := by
    rw [← c]
    simp only [trace,cov,dot,energy,pow_two]
  have bound := scan_scale (T:=T) (Nat.pos_of_ne_zero eq) fit full A.H A.Q A.decode
  rw [x] at bound
  have z := bound.trans (mul_le_mul_of_nonneg_left y (le_trans (by positivity) cap))
  have z' := pow_le_pow_left₀ (show (0:ℝ) ≤ (T:ℝ)*q/32 by positivity)
    (show (T:ℝ)*q/32 ≤ ((T:ℝ)+1)*q/32 by linarith) 2
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<T by positivity)
  linarith [mul_le_mul_of_nonneg_left s (sq_nonneg (T:ℝ))]

#print axioms level_bound
#print axioms slab_bound
#print axioms event_floor
end Roster.Depth
