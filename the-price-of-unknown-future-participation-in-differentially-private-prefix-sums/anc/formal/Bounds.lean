import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

import Mathlib.Algebra.BigOperators.Fin
open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace Roster


namespace Charges
open Real

theorem inv_step (n : ℕ) :
    1 / √((n:ℝ)+1) ≤ 2 * (√((n:ℝ)+1) - √(n:ℝ)) := by
  apply (div_le_iff₀ (by positivity : 0 < √((n:ℝ)+1))).mpr
  nlinarith [sq_nonneg (√((n:ℝ)+1)-√(n:ℝ)),
    sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity), sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]

theorem inv_sum (n : ℕ) :
    (∑ i ∈ range (n+1), 1 / √((i:ℝ)+1)) ≤ 2*√((n:ℝ)+1)-1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have h := inv_step (n+1)
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    linarith

theorem charge_sum (l : ℕ) :
    1/((l:ℝ)+1) + (∑ i ∈ range l, 1 / √((i:ℝ)+1)) / (2*√((l:ℝ)+1)) ≤ 1 := by
  cases l with
  | zero => norm_num
  | succ n =>
    let x := (n:ℝ)+1
    simp only [Nat.cast_add, Nat.cast_one]
    change 1/(x+1) + (∑ i ∈ range (n+1), 1 / √((i:ℝ)+1)) / (2*√(x+1)) ≤ 1
    have hx : 0 < x := by unfold x; positivity
    have hm : 1 ≤ √(x+1) := by
      simpa using sqrt_le_sqrt (show (1:ℝ) ≤ x+1 by linarith)
    have h := inv_sum n
    change _ ≤ 2*√x-1 at h
    have aux : (2*√x-1)*√(x+1) ≤ 2*x := by
      nlinarith [sq_nonneg (√(x+1)-√x),sq_sqrt hx.le,
        sq_sqrt (show 0 ≤ x+1 by positivity)]
    have he : 0 < √(x+1) := by positivity
    have rat : (∑ i ∈ range (n+1), 1 / √((i:ℝ)+1)) / (2*√(x+1)) ≤ x/(x+1) := by
      have rt := (mul_le_mul_of_nonneg_right h he.le).trans aux
      apply (div_le_iff₀ (by positivity : 0 < 2*√(x+1))).mpr
      apply le_of_mul_le_mul_right _ he
      rw [mul_assoc (x/(x+1)), mul_assoc (2:ℝ), ← pow_two, sq_sqrt (by positivity)]
      convert rt using 1
      field_simp
    have eq : 1/(x+1)+x/(x+1) = 1 := by field_simp; ring
    linarith

/-- The mechanism may charge every occurrence separately. Counts are defined,
    not assumed, and all interval overlaps are allowed. -/
theorem budget {ι τ : Type} (s : Finset ι) (hits : Finset τ)
    (present : ι → τ → Prop) [∀ i, DecidablePred (present i)]
    (v h : ι → ℝ) (b : τ → ℝ)
    (positive : ∀ i ∈ s, 0 < v i)
    (count : ∀ i ∈ s, ((hits.filter (present i)).card : ℝ) ≤ h i)
    (localBound : ∀ t ∈ hits, (∑ i ∈ s, if present i t then h i/v i else 0) ≤ 1/b t)
    (charge : ∑ t ∈ hits, 1/b t ≤ 1) :
    (∑ i ∈ s, ((hits.filter (present i)).card : ℝ)^2/v i) ≤ 1 := by
  have hb := sum_le_sum localBound
  rw [sum_comm] at hb
  apply le_trans _ (hb.trans charge)
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, pow_two]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (count i hi) (by positivity)) (positive i hi).le

/-- The trace summation at one disjoint index. h is a maximum count,
    b the endpoint charge, w the duration of usage. -/
theorem trace_index {ι : Type} (s : Finset ι) (w h b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {U V : ℝ} (hh : ∑ i ∈ s, w i * h i ^ 2 ≤ U)
    (hb : ∑ i ∈ s, w i * b i ^ 2 ≤ V) :
    (∑ i ∈ s, w i * h i * b i)^2 ≤ U * V := by
  have c := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * h i) (fun i => √(w i)*b i)
  have eq (i : ι) : √(w i) * h i * (√(w i)*b i) = w i * h i * b i := by
    calc
      _ = (√(w i))^2*h i*b i := by ring
      _ = _ := by rw [sq_sqrt (hw i)]
  simp only [eq, mul_pow, sq_sqrt (hw _)] at c
  have nn (f : ι → ℝ) : 0 ≤ ∑ i ∈ s, w i * f i^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  exact c.trans (mul_le_mul hh hb (nn b) ((nn h).trans hh))
end Charges

namespace Transfer
open Finset
variable {ι κ τ : Type} [Fintype κ]

def energy (v : κ → ℝ) := ∑ j, v j ^ 2

theorem parallelogram (v w : κ → ℝ) :
    energy (fun i => v i + w i) + energy (fun i => v i - w i) =
      2 * (energy v + energy w) := by
  unfold energy
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Extract a deterministic choice of stage signs. -/
theorem signed_sum (s : Finset ι) (v : ι → κ → ℝ) :
    ∃ sign : ι → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) ∧
      ∑ i ∈ s, energy (v i) ≤ energy (fun j => ∑ i ∈ s, sign i * v i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [energy]⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz,hn⟩ := ih
    let w := fun j => ∑ i ∈ s, z i * v i j
    have par := parallelogram w (v a)
    have ext (c : ℝ) : (fun j => ∑ i ∈ insert a s, (if i = a then c else z i) * v i j) =
        (fun j => w j + c * v a j) := by
      funext j
      simp only [sum_insert ha, ↓reduceIte]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp [show i ≠ a from fun h => ha (h ▸ hi)]
    have ok (c : ℝ) (hc : c = 1 ∨ c = -1) :
        ∀ i, (if i = a then c else z i) = 1 ∨ (if i = a then c else z i) = -1 := by
      intro i
      split
      · exact hc
      · exact hz i
    change _ ≤ energy w at hn
    rcases le_total (energy (fun j => w j + v a j)) (energy (fun j => w j - v a j)) with h|h
    · refine ⟨_,ok (-1) (Or.inr rfl),?_⟩
      rw [ext, sum_insert ha]
      simp only [neg_one_mul, ← sub_eq_add_neg]
      linarith
    · refine ⟨_,ok 1 (Or.inl rfl),?_⟩
      rw [ext, sum_insert ha]
      simp only [one_mul]
      linarith

/-- Each v i is the full whitened response to the i-th stage of one user.
    The retained row sets may even overlap across distinct input stages. -/
theorem budget (s : Finset ι) (v : ι → κ → ℝ) (rows : ι → Finset κ)
    (priv : ∀ sign : ι → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) →
       energy (fun j => ∑ i ∈ s, sign i * v i j) ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ rows i, (v i j)^2 ≤ 1 := by
  obtain ⟨z,hz,h⟩ := signed_sum s v
  apply le_trans _ (h.trans (priv z hz))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
    (subset_univ (rows i)) (fun j _ _ => sq_nonneg _)

/-- Average over a fixed set of scan identities and lower each stage charge. -/
theorem scan_budget (s : Finset ι) (t : Finset τ) (ht : t.Nonempty)
    (e : ι → ℝ) (E : ι → τ → ℝ)
    (user : ∀ i ∈ t, ∑ j ∈ s, E j i ≤ 1)
    (stage : ∀ j ∈ s, t.card * e j ≤ ∑ i ∈ t, E j i) :
    ∑ j ∈ s, e j ≤ 1 := by
  have h := sum_le_sum stage
  rw [← mul_sum,sum_comm] at h
  have ht' : (0:ℝ) < t.card := by exact_mod_cast card_pos.mpr ht
  apply le_of_mul_le_mul_left _ ht'
  apply h.trans
  simpa using sum_le_sum user

/-- Repeated-scan row selection, zero-based. A report of scan i at
    offset o has arrived by row o+j*w+r exactly when i ≤ j. -/
theorem scan_entry (i j o r w : ℕ) (hr : r < w) :
    i*w+o ≤ o+j*w+r ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hs
    have k := Nat.mul_le_mul_right w (show j+1 ≤ i by omega)
    rw [Nat.add_mul,one_mul] at k
    omega
  · intro h
    have k := Nat.mul_le_mul_right w h
    omega

theorem scan_rows_fit (n j o r w : ℕ) (hj : j+1 < n) (ho : o < w) (hr : r < w) :
    o+j*w+r < n*w := by
  have k := Nat.mul_le_mul_right w (show j+2 ≤ n by omega)
  rw [Nat.add_mul, two_mul] at k
  omega

/-- Frobenius product test. X and Y are flattened finite arrays. -/
theorem dual_block (X Y : κ → ℝ) (w tr e N : ℝ)
    (hw : 0 ≤ w) (test : w ≤ ∑ i, X i * Y i)
    (hx : energy X ≤ tr) (hy : energy Y ≤ N*e) :
    w^2 ≤ tr * (N*e) := by
  have hx0 : 0 ≤ energy X := sum_nonneg (fun _ _ => sq_nonneg _)
  have hy0 : 0 ≤ energy Y := sum_nonneg (fun _ _ => sq_nonneg _)
  exact (pow_le_pow_left₀ hw test 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ X Y).trans (mul_le_mul hx hy hy0 (hx0.trans hx)))

end Transfer

/- Natural logarithms for the asymptotic statement, exact base-two
   rounding for the finite profile. -/
open Real
def depth (T : ℕ) : ℝ := (Nat.log 2 T : ℝ) + 1
def clipped (K T : ℕ) : ℝ := min (K : ℝ) (T : ℝ)
def profile (k L : ℝ) : ℝ := 1 + max 0 (log (k/L) / log 2)
def upper (k L : ℝ) : ℝ := min k (L * profile k L)
def factor : ℝ := 1 + 2 / log 2

theorem depth_spec {T : ℕ} (ht : 0 < T) :
    0 < depth T ∧ depth T ≤ T ∧
    (depth T - 1) * log 2 ≤ log T ∧ log T ≤ depth T * log 2 := by
  have lo : (2:ℝ) ^ Nat.log 2 T ≤ (T:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 ht.ne'
  have hi : (T:ℝ) ≤ (2:ℝ) ^ (Nat.log 2 T + 1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) T).le
  have a := log_le_log (by positivity) lo
  have b := log_le_log (by positivity) hi
  rw [log_pow] at a b
  unfold depth
  refine ⟨by positivity, ?_, by simpa using a, by simpa using b⟩
  exact_mod_cast Nat.succ_le_of_lt (Nat.log_lt_self 2 ht.ne')

theorem coarse_upper {k L : ℝ} (hk : 0 < k) (hl : 0 < L) :
    upper k L ≤ factor * √(k*L) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hf : 1 ≤ factor := by unfold factor; exact le_add_of_nonneg_right (by positivity)
  rcases le_total k L with e|e
  · have ss := sqrt_le_sqrt (mul_le_mul_of_nonneg_left e hk.le)
    rw [← pow_two, sqrt_sq hk.le] at ss
    exact (min_le_left _ _).trans (ss.trans (le_mul_of_one_le_left (by positivity) hf))
  · have hx : 1 ≤ k / L := (le_div_iff₀ hl).mpr (by simpa)
    have hy := sqrt_le_sqrt hx
    rw [sqrt_one] at hy
    have ly := log_le_sub_one_of_pos (sqrt_pos_of_pos (by positivity : 0 < k/L))
    rw [log_sqrt (by positivity)] at ly
    have hd : log (k/L)/log 2 ≤ (2/log 2) * √(k/L) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h2.le
    have hp : profile k L ≤ factor * √(k/L) := by
      unfold profile factor
      rw [max_eq_right (div_nonneg (log_nonneg hx) h2.le)]
      linarith
    apply (min_le_right _ _).trans
    refine (mul_le_mul_of_nonneg_left hp hl.le).trans_eq ?_
    rw [mul_left_comm L, ← sqrt_sq hl.le, ← sqrt_mul (sq_nonneg L)]
    congr 2
    rw [sqrt_sq hl.le]
    field_simp

def linear (K : ℕ → ℕ) (X : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c * (K i : ℝ) ≤ X i

/-- The analytic inputs are explicit. No bound on the Gaussian optimum is axiomatized. -/
theorem threshold (K T : ℕ → ℕ) (X : ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop)
    (ht : ∀ i, 0 < T i)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (lo : ∀ᶠ i in atTop, a * min (clipped (K i) (T i)) (depth (T i)) ≤ X i)
    (hi : ∀ᶠ i in atTop, X i ≤ b * upper (clipped (K i) (T i)) (depth (T i))) :
    (∀ᶠ i in atTop, X i ≤ b * (K i : ℝ)) ∧
    (linear K X ↔ linear K (fun i => log (T i : ℝ))) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hf : 0 < factor := by unfold factor; positivity
  refine ⟨hi.mono fun i h => h.trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (min_le_left _ _)) hb.le), ?_⟩
  constructor
  · rintro ⟨c,hc,claim⟩
    let v := (c/(b*factor))^2
    have hv : 0 < v := by unfold v; positivity
    refine ⟨v/2*log 2, by positivity, ?_⟩
    filter_upwards [hi, claim, grow.eventually (eventually_ge_atTop (2/v))]
      with i h g big
    have nz : 0 < (K i : ℝ) := lt_of_lt_of_le (by positivity) big
    have hp : 0 < (T i : ℝ) := by exact_mod_cast ht i
    have ⟨hL,_,ld,_⟩ := depth_spec (ht i)
    have hk : 0 < clipped (K i) (T i) := lt_min nz hp
    have r := (g.trans h).trans (mul_le_mul_of_nonneg_left (coarse_upper hk hL) hb.le)
    have z : c/(b*factor) * K i ≤ √(clipped (K i) (T i)*depth (T i)) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity : 0 < b*factor)).mpr (by linarith)
    have zz := pow_le_pow_left₀ (by positivity) z 2
    rw [sq_sqrt (by positivity),mul_pow] at zz
    have vc : v * K i ≤ depth (T i) := by
      apply le_of_mul_le_mul_right _ nz
      have p := mul_le_mul_of_nonneg_right
        (show clipped (K i) (T i) ≤ K i from min_le_left _ _) hL.le
      unfold v
      linarith
    have two := (div_le_iff₀ hv).mp big
    apply le_trans _ ld
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  · rintro ⟨c,hc,claim⟩
    refine ⟨a * min 1 (c/log 2), mul_pos ha (lt_min (by norm_num) (by positivity)), ?_⟩
    filter_upwards [lo, claim] with i h g
    obtain ⟨_,hl,_,hd⟩ := depth_spec (ht i)
    have t : min 1 (c / log 2) * K i ≤ depth (T i) := by
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ h2).mpr (g.trans hd)
    have z : min 1 (c / log 2) * K i ≤ (K i : ℝ) :=
      mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_min (le_min z (t.trans hl)) t) ha.le) h

/-- Monotonicity in the allowed cap plus a single explicit family for each
    smaller cap suffices for the uniform lower envelope. -/
theorem from_finite {K T : ℕ} (X : ℕ → ℝ) (ht : 0 < T) (base : 1 ≤ X K)
    (mono : Monotone X)
    (witness : ∀ d : ℕ, 0 < d → 2^(16*d) ≤ T → (d:ℝ)/100 ≤ X d) :
    (1/3200:ℝ) * min (clipped K T) (depth T) ≤ X K := by
  let d := min K (Nat.log 2 T / 16)
  have b := min_le_right (clipped K T) (depth T)
  by_cases h : d = 0
  · by_cases hk : K = 0
    · have a := min_le_left (clipped K T) (depth T)
      have c : clipped K T ≤ 0 := by simp [clipped,hk]
      linarith
    · have hlog : Nat.log 2 T < 16 := by unfold d at h; omega
      have small : depth T ≤ 16 := by
        unfold depth
        exact_mod_cast (show Nat.log 2 T + 1 ≤ 16 by omega)
      linarith
  have dl : 16*d ≤ Nat.log 2 T := by unfold d; omega
  have he := (Nat.pow_le_pow_right (by decide : 0 < 2) dl).trans
    (Nat.pow_log_le_self 2 ht.ne')
  have low := (witness d (Nat.pos_of_ne_zero h) he).trans (mono (min_le_left _ _))
  have dd : min (clipped K T) (depth T) ≤ 32*(d:ℝ) := by
    rcases le_total K (Nat.log 2 T / 16) with h1|h1
    · have eq : d = K := min_eq_left h1
      rw [eq]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) K]))
    · have h2 : Nat.log 2 T + 1 ≤ 32*d := by unfold d at *; omega
      apply b.trans
      unfold depth
      exact_mod_cast h2
  linarith

/-- Conditional main result with no asymptotic lower bound assumed. -/
theorem price_iff (K T : ℕ → ℕ) (X : ℕ → ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop) (ht : ∀ i, 0 < T i)
    (base : ∀ i, 1 ≤ X i (K i)) (mono : ∀ i, Monotone (X i))
    (witness : ∀ i d : ℕ, 0 < d → 2^(16*d) ≤ T i → (d:ℝ)/100 ≤ X i d)
    (b : ℝ) (hb : 0 < b)
    (hi : ∀ᶠ i in atTop, X i (K i) ≤ b * upper (clipped (K i) (T i)) (depth (T i))) :
    (∀ᶠ i in atTop, X i (K i) ≤ b * (K i : ℝ)) ∧
    (linear K (fun i => X i (K i)) ↔ linear K (fun i => log (T i : ℝ))) := by
  exact threshold K T _ grow ht (1/3200) b (by norm_num) hb
    (Eventually.of_forall fun i => from_finite (X i) (ht i) (base i) (mono i) (witness i)) hi

#print axioms Charges.charge_sum
#print axioms Charges.budget
#print axioms Charges.trace_index
#print axioms Transfer.budget
#print axioms Transfer.scan_budget
#print axioms Transfer.scan_entry
#print axioms Transfer.scan_rows_fit
#print axioms Transfer.dual_block
#print axioms threshold
#print axioms price_iff
end Roster
