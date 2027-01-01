import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

/-- Convolution for the distance to the next occupied slot. -/
theorem convolution (n p r : ℕ) :
    (∑ i ∈ range n, (i+p).choose p * (n-1-i).choose r) =
    (n+p).choose (r+p+1) := by
  induction p generalizing n with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, one_mul]
    rw [sum_range_reflect (fun i => i.choose r)]
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  | succ p ih =>
    induction n with
    | zero =>
      rw [sum_range_zero, Nat.choose_eq_zero_of_lt (by omega : 0 + p.succ < r+p.succ+1)]
    | succ n hn =>
      have step : ∀ i, (i+1+p.succ).choose p.succ =
          (i+1+p).choose p + (i+p.succ).choose p.succ := by
        intro i
        rw [show i+1+p.succ = (i+p.succ)+1 by omega, Nat.choose_succ_succ,
            show i+1+p = i+p.succ by omega]
      have hp := ih (n+1)
      rw [sum_range_succ'] at hp ⊢
      simp only [Nat.zero_add, Nat.choose_self, one_mul, step, add_mul,
        sum_add_distrib, show ∀ i, n+1-1-(i+1)=n-1-i by intro; omega] at hp ⊢
      rw [show n.succ+p.succ = (n+p.succ)+1 by omega, Nat.choose_succ_succ]
      rw [show n+1+p=n+p.succ by omega,show r+p+1=r+p.succ by omega] at hp
      rw [hn]
      rw [← hp]
      simp only [Nat.succ_eq_add_one]
      ac_rfl

def mass (n s i : ℕ) : ℝ := ((n-1-i).choose s : ℝ) / n.choose (s+1)
def avg (n s : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, mass n s i * f i

theorem choose_avg (n s p : ℕ) :
    avg n s (fun i => ((i+p).choose p : ℝ)) =
    ((n+p).choose (s+p+1) : ℝ) / n.choose (s+1) := by
  have key := congrArg Nat.cast (α := ℕ) (β := ℝ) (convolution n p s)
  simp only [Nat.cast_sum, Nat.cast_mul] at key
  rw [← key, div_eq_mul_inv, sum_mul]
  unfold avg mass
  apply sum_congr rfl
  intro i _
  ring

theorem total_mass (n s : ℕ) (h : s+1 ≤ n) : avg n s (fun _ => 1) = 1 := by
  have hp : (0:ℝ) < (n.choose (s+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
  simpa [div_self hp.ne'] using choose_avg n s 0

theorem choose_step (n s p : ℕ) :
    (↑(n+p+1) : ℝ) * ((n+p).choose (s+p+1) : ℝ) =
    ((n+(p+1)).choose (s+(p+1)+1) : ℝ) * (↑(s+p+2) : ℝ) := by
  exact_mod_cast Nat.add_one_mul_choose_eq (n+p) (s+p+1)

theorem rise (n s p : ℕ) (h : s+1 ≤ n) :
    avg n s (fun i => ((i+p).choose p : ℝ)) =
    ∏ j ∈ range p, ((n:ℝ)+1+j)/((s:ℝ)+2+j) := by
  induction p with
  | zero => simpa using total_mass n s h
  | succ p ih =>
    rw [choose_avg, prod_range_succ, ← ih, choose_avg]
    have hp := choose_step n s p
    push_cast at hp
    have hc : (0:ℝ) < (n.choose (s+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
    field_simp
    nlinarith only [hp]

theorem rise_factor (i p : ℕ) :
    ((i+p).choose p : ℝ) * p.factorial =
    ∏ j ∈ range p, ((i:ℝ)+1+j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [prod_range_succ, ← ih, Nat.factorial_succ]
    have he := Nat.add_one_mul_choose_eq (i+p) p
    have hh : ((i:ℝ)+p+1)*((i+p).choose p : ℝ) =
      ((i+p.succ).choose p.succ : ℝ)*((p:ℝ)+1) := by exact_mod_cast he
    push_cast
    linear_combination -(p.factorial:ℝ)*hh

theorem raw_moment (n s p : ℕ) (h : s+1 ≤ n) :
    avg n s (fun i => ∏ j ∈ range p, ((i:ℝ)+1+j)) =
    p.factorial * ∏ j ∈ range p, ((n:ℝ)+1+j)/((s:ℝ)+2+j) := by
  rw [← rise n s p h]
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← rise_factor i p]
  ring

theorem third (n s : ℕ) (h : s+1 ≤ n) :
    avg n s (fun i => ((i:ℝ)+1)^3) =
    6 * (((n:ℝ)+1)/((s:ℝ)+2)) * (((n:ℝ)+2)/((s:ℝ)+3)) * (((n:ℝ)+3)/((s:ℝ)+4)) -
    6 * (((n:ℝ)+1)/((s:ℝ)+2)) * (((n:ℝ)+2)/((s:ℝ)+3)) +
    (((n:ℝ)+1)/((s:ℝ)+2)) := by
  let R (p i : ℕ) := ∏ j ∈ range p, ((i:ℝ)+1+j)
  have eq : avg n s (fun i => ((i:ℝ)+1)^3) =
      avg n s (R 3) - 3 * avg n s (R 2) + avg n s (R 1) := by
    unfold avg
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    norm_num [R, prod_range_succ]
    ring
  rw [eq]
  unfold R
  rw [raw_moment n s 3 h,raw_moment n s 2 h,raw_moment n s 1 h]
  norm_num [prod_range_succ, Nat.factorial]
  simp only [show (s:ℝ)+2+1=s+3 by ring, show (n:ℝ)+1+1=n+2 by ring,
     show (n:ℝ)+1+2=n+3 by ring, show (s:ℝ)+2+2=s+4 by ring]
  field_simp
  ring

theorem fourth (n s : ℕ) (h : s+1 ≤ n) :
    avg n s (fun i => ((i:ℝ)+1)^4) ≤ 24 * (((n:ℝ)+1)/((s:ℝ)+2))^4 := by
  have hm : (s:ℝ)+2 ≤ n+1 := by exact_mod_cast (show s+2 ≤ n+1 by omega)
  calc
    _ ≤ avg n s (fun i => ∏ j ∈ range 4, ((i:ℝ)+1+j)) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by unfold mass; positivity)
      norm_num [prod_range_succ]
      nlinarith [show 0 ≤ (i:ℝ)^3 by positivity]
    _ = _ := raw_moment n s 4 h
    _ ≤ _ := by
      have hv : ((4:ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have bound (i : ℕ) :
          ((n:ℝ)+1+i)/((s:ℝ)+2+i) ≤ ((n:ℝ)+1)/((s:ℝ)+2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ i by positivity)]
      have ep (k : ℕ) : (∏ j ∈ range k, ((n:ℝ)+1+j)/((s:ℝ)+2+j)) ≤
          (((n:ℝ)+1)/((s:ℝ)+2))^k := by
        induction k with
        | zero => simp
        | succ k hk =>
          rw [prod_range_succ, pow_succ]
          exact mul_le_mul hk (bound k) (by positivity) (by positivity)
      exact ep 4

def target (a : ℝ) := (6-6*a+a^2)/12
def midpoint (N S : ℝ) := target (S/N) - (1-S/N)*(S*(3-S/N)+2)/(2*(S+1)*(S+2))
def floorRisk (N S : ℝ) (m c : ℕ) :=
  S^3/(12*N^3) * avg m c (fun i => ((i:ℝ)+1)^3 / (1+((i:ℝ)+1)/N)^2)

theorem exact_midpoint (n s : ℕ) (h : s+1 ≤ n) :
    ((s:ℝ)+2)^3/(12*((n:ℝ)+1)^3) * avg n s (fun i => ((i:ℝ)+1)^3) =
      midpoint ((n:ℝ)+1) ((s:ℝ)+2) := by
  rw [third n s h]
  unfold midpoint target
  have h1 : (s:ℝ)+2+1 = s+3 := by ring
  have h2 : (s:ℝ)+2+2 = s+4 := by ring
  rw [h1,h2]
  field_simp
  ring

theorem gap_loss (N x : ℝ) (hN : 0 < N) (hx : 0 ≤ x) :
    x^3 - x^3/(1+x/N)^2 ≤ (2/N)*x^4 := by
  have hu : 0 ≤ x/N := by positivity
  have hh : 1 - 1/(1+x/N)^2 ≤ 2*(x/N) := by
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x/N), show 0 ≤ (x/N)^3 by positivity]
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ x^3 by positivity) using 1 <;> ring_nf

theorem floor_close (n s : ℕ) (h : s+1 ≤ n) :
    midpoint ((n:ℝ)+1) ((s:ℝ)+2) - 4/((s:ℝ)+2) ≤
    floorRisk ((n:ℝ)+1) ((s:ℝ)+2) n s := by
  let N : ℝ := n+1
  let S : ℝ := s+2
  have np : 0 < N := by unfold N; positivity
  have sp : 0 < S := by unfold S; positivity
  rw [← exact_midpoint n s h,sub_le_comm]
  unfold floorRisk
  rw [← mul_sub]
  have diff : avg n s (fun i => ((i:ℝ)+1)^3) -
      avg n s (fun i => ((i:ℝ)+1)^3 / (1+((i:ℝ)+1)/N)^2) ≤
      (2/N)*avg n s (fun i => ((i:ℝ)+1)^4) := by
    unfold avg
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    dsimp only
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gap_loss N _ np (by positivity)) (by unfold mass; positivity)
  have key := diff.trans (mul_le_mul_of_nonneg_left (fourth n s h) (by positivity))
  refine (mul_le_mul_of_nonneg_left key (show 0 ≤ S^3/(12*N^3) by positivity)).trans ?_
  change S^3/(12*N^3)*(2/N*(24*(N/S)^4)) ≤ 4/S
  apply le_of_eq
  field_simp
  ring

theorem midpoint_bounds {N S : ℝ} (hS : 0 < S) (h : S ≤ N) (hN1 : 1 ≤ N) :
    target (S/N) - 3/(2*S) ≤ midpoint N S ∧
    midpoint N S + (1-S/N)*(1+1/N)/(2*(S+1)*(S+2)) ≤ target (S/N) := by
  have hn := hS.trans_le h
  have ha : 0 ≤ S/N := by positivity
  have hb : S/N ≤ 1 := (div_le_one hn).mpr h
  unfold midpoint
  constructor
  · apply sub_le_sub_left
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 1 * (S*3+2) * (2*S) := by
        have he : 0 ≤ S*(3-S/N)+2 := by nlinarith [mul_le_mul_of_nonneg_left hb hS.le]
        gcongr <;> linarith
      _ ≤ _ := by nlinarith
  ·
    have hd : (1-S/N)*(1+1/N) ≤ (1-S/N)*(S*(3-S/N)+2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have he : 1 ≤ N := by exact hN1
      have hi := (div_le_one hn).mpr he
      nlinarith [mul_le_mul_of_nonneg_left hb hS.le]
    linarith [div_le_div_of_nonneg_right hd (show (0:ℝ) ≤ 2*(S+1)*(S+2) by positivity)]

/-- N=n+1 invitees, S=s+2 successes. No asymptotic or spacing assumptions. -/
theorem finite_sandwich (n s : ℕ) (h : s+1 ≤ n) :
    let N : ℝ := n+1
    let S : ℝ := s+2
    target (S/N) - 11/(2*S) ≤ floorRisk N S n s ∧
    S^3/(12*N^3) * avg n s (fun i => ((i:ℝ)+1)^3) +
       (1-S/N)*(1+1/N)/(2*(S+1)*(S+2)) ≤ target (S/N) := by
  intro N S
  have hs : 0 < S := by unfold S; positivity
  have hn : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh : S ≤ N := by
    unfold S N
    exact_mod_cast (show s+2 ≤ n+1 by omega)
  obtain ⟨a,b⟩ := midpoint_bounds hs hh hn
  constructor
  · have hz : target (S/N)-11/(2*S) = target (S/N)-3/(2*S)-4/S := by ring
    rw [hz]
    exact (sub_le_sub_right a _).trans (floor_close n s h)
  · dsimp [S,N]
    rw [exact_midpoint n s h]
    exact b

/-- A padded window has a cubic cost bounded by its tangent. -/
theorem cubic_window {ι : Type} (I : Finset ι) (l : ι → ℝ) (x : ℝ)
    (hl : ∀ i ∈ I, 0 ≤ l i) (hx : 0 ≤ x) (hm : ∑ i ∈ I, l i = I.card * x) :
    I.card * x^3 ≤ ∑ i ∈ I, (l i)^3 := by
  calc
    _ = ∑ i ∈ I, (3*x^2*l i - 2*x^3) := by
      rw [sum_sub_distrib, ← mul_sum, hm, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      nlinarith [mul_nonneg (sq_nonneg (l i - x)) (show 0 ≤ l i + 2*x by linarith [hl i hi])]

/-- Conversion of the staggered-quantizer sum (Samarawickrama et al., 2010, eq. 16) into the
    scaled midpoint risk. Width unit is 1/N; multiplication by S^2 is included. -/
theorem staggered_eq (n s : ℕ) (h : s+1 ≤ n) :
    let N : ℝ := n+1
    let S : ℝ := s+2
    S^2 / (12*N^2*((n+1).choose (s+2) : ℝ)) *
      (∑ i ∈ range n, ((n-1-i).choose s : ℝ)*((i:ℝ)+1)^3) = midpoint N S := by
  intro N S
  have hc : 0 < (n.choose (s+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
  have hn : 0 < N := by unfold N; positivity
  have hs : 0 < S := by unfold S; positivity
  have key : N*(n.choose (s+1) : ℝ) = ((n+1).choose (s+2) : ℝ)*S := by
    unfold N S
    exact_mod_cast Nat.add_one_mul_choose_eq n (s+1)
  have hd := (eq_div_iff hs.ne').mpr key.symm
  unfold N S at *
  rw [← exact_midpoint n s h, hd]
  unfold avg mass
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  field_simp


/-- Window ending at j, with zero extension at both ends. -/
def padded (N h j : ℕ) (l : ℕ → ℝ) :=
  ∑ r ∈ range (N+1), ∑ b ∈ range h, if j = r+b then l r else 0

theorem padded_total (N h : ℕ) (l : ℕ → ℝ) (hs : ∑ r ∈ range (N+1), l r = 1) :
    ∑ j ∈ range (N+h), padded N h j l = (h:ℝ) := by
  unfold padded
  rw [sum_comm]
  calc
    _ = ∑ r ∈ range (N+1), (h:ℝ) * l r := by
      apply sum_congr rfl
      intro r hr
      rw [sum_comm]
      have hh : ∀ b ∈ range h, (∑ j ∈ range (N+h), if j = r+b then l r else 0) = l r := by
        intro b hb
        have hx := mem_range.mp hb
        have hy := mem_range.mp hr
        rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
      rw [sum_congr rfl hh, sum_const, card_range, nsmul_eq_mul]
    _ = _ := by rw [← mul_sum, hs, mul_one]

theorem padded_cube (N h : ℕ) (hh : 0 < h) (l : ℕ → ℝ)
    (hs : ∑ r ∈ range (N+1), l r = 1) (hl : ∀ r ∈ range (N+1), 0 ≤ l r) :
    (h:ℝ)^3/((N:ℝ)+h)^2 ≤ ∑ j ∈ range (N+h), (padded N h j l)^3 := by
  have hn : 0 < (N:ℝ)+h := by positivity
  have hm : (∑ j ∈ range (N+h), padded N h j l) =
      ((range (N+h)).card:ℝ)*((h:ℝ)/(N+h)) := by
    rw [padded_total N h l hs, card_range, Nat.cast_add]
    field_simp
  have hx (j : ℕ) (_ : j ∈ range (N+h)) : 0 ≤ padded N h j l := by
    apply sum_nonneg
    intro r hr
    apply sum_nonneg
    intro b _
    split
    · exact hl r hr
    · exact le_rfl
  refine le_trans (le_of_eq ?_) (cubic_window _ _ _ hx (by positivity) hm)
  rw [card_range, Nat.cast_add]
  field_simp

/-- Uniform finite converse for the deterministic weighted window functional,
    for every placement of nonnegative gaps. -/
theorem window_converse (n s : ℕ) (h : s+1 ≤ n) (l : ℕ → ℝ)
    (hs : ∑ r ∈ range (n+1+1), l r = 1) (hl : ∀ r ∈ range (n+1+1), 0 ≤ l r) :
    let N : ℝ := n+1
    let S : ℝ := s+2
    target (S/N) - 11/(2*S) ≤ S^2/12 * avg n s (fun i =>
      S/N * ∑ j ∈ range (n+1+(i+1)), (padded (n+1) (i+1) j l)^3) := by
  intro N S
  refine (finite_sandwich n s h).1.trans ?_
  unfold floorRisk avg
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have hn : 0 < N := by unfold N; positivity
  have hp : 0 < S := by unfold S; positivity
  have hm : 0 ≤ mass n s i := by unfold mass; positivity
  have hw := padded_cube (n+1) (i+1) (by omega) l hs hl
  simp only [Nat.cast_add_one] at hw
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ S/N)) hm) (by positivity : 0 ≤ S^2/12))
  change S^3/(12*N^3)*(mass n s i*(((i:ℝ)+1)^3/(1+((i:ℝ)+1)/N)^2)) =
    S^2/12*(mass n s i*(S/N*(((i:ℝ)+1)^3/(N+((i:ℝ)+1))^2)))
  field_simp


/-- Original cells are indexed from 0 to N. The thresholds between cells a
    and b have indices in [a,b). Thus the allowed rosters form this powerset. -/
def avoiding (N S a b : ℕ) := powersetCard S (range N \ Ico a b)

theorem avoiding_card (N S a b : ℕ) (hb : b ≤ N) :
    (avoiding N S a b).card = (N-(b-a)).choose S := by
  have hs : Ico a b ⊆ range N := by
    intro x hx
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hx).2 hb)
  rw [avoiding, card_powersetCard, card_sdiff_of_subset hs, card_range, Nat.card_Ico]

/-- Padded windows whose right endpoints include both extreme indices. -/
def covering (N h a b : ℕ) := (range (N+h)).filter (fun j => b ≤ j ∧ j < a+h)

theorem covering_card (N h a b : ℕ) (ha : a ≤ b) (hb : b ≤ N) :
    (covering N h a b).card = h-(b-a) := by
  have he : covering N h a b = Ico b (a+h) := by
    ext j
    simp only [covering, mem_filter, mem_range, mem_Ico]
    omega
  rw [he,Nat.card_Ico]
  omega

theorem kernel_sum (n s d : ℕ) (hd : d ≤ n+1) :
    (∑ i ∈ range n, (i+1-d) * (n-1-i).choose s) = (n+1-d).choose (s+2) := by
  by_cases hv : d ≤ n
  · have hz : (∑ i ∈ range d, (i+1-d) * (n-1-i).choose s) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [show i+1-d = 0 by omega,zero_mul]
    rw [show n=d+(n-d) by omega, sum_range_add]
    simp only [show d+(n-d)=n by omega, hz, zero_add]
    have hc := convolution (n-d) 1 s
    simp only [Nat.choose_one_right] at hc
    rw [show n+1-d = n-d+1 by omega]
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro i _
    rw [show d+i+1-d=i+1 by omega, show n-1-(d+i) = n-d-1-i by omega]
  · rw [Nat.choose_eq_zero_of_lt (show n+1-d < s+2 by omega)]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [show i+1-d = 0 by omega,zero_mul]

/-- Apply to a = min(i,j,k) and b = max(i,j,k). Each ordered cubic
    monomial gets exactly the same multiplicity on the two sides. -/
theorem cubic_multiplicity (n s a b : ℕ) (ha : a ≤ b) (hb : b ≤ n+1) :
    (avoiding (n+1) (s+2) a b).card =
      ∑ i ∈ range n, (covering (n+1) (i+1) a b).card * (n-1-i).choose s := by
  rw [avoiding_card _ _ _ _ hb]
  simp_rw [fun h => covering_card (n+1) h a b ha hb]
  exact (kernel_sum n s (b-a) (by omega)).symm

end Dropout

#print axioms Dropout.convolution
#print axioms Dropout.choose_avg
#print axioms Dropout.total_mass
#print axioms Dropout.choose_step
#print axioms Dropout.rise
#print axioms Dropout.rise_factor
#print axioms Dropout.raw_moment
#print axioms Dropout.third
#print axioms Dropout.fourth
#print axioms Dropout.exact_midpoint
#print axioms Dropout.gap_loss
#print axioms Dropout.floor_close
#print axioms Dropout.midpoint_bounds
#print axioms Dropout.finite_sandwich
#print axioms Dropout.cubic_window
#print axioms Dropout.staggered_eq
#print axioms Dropout.padded_total
#print axioms Dropout.padded_cube
#print axioms Dropout.window_converse
#print axioms Dropout.avoiding_card
#print axioms Dropout.covering_card
#print axioms Dropout.kernel_sum
#print axioms Dropout.cubic_multiplicity
