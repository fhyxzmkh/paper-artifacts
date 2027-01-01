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


/- A selected play of the four-way game. At each fork, within each half,
   permute its four copies so the chosen copy has index 0. This is a
   labelling convention for a completed play, not advance knowledge. -/
inductive Play : ℕ → Type where
  | leaf (e : ℝ) : Play 0
  | fork {n : ℕ} (a b : Fin 4 → Play n) : Play (n+1)

namespace Play
variable {n : ℕ}

def win : {n : ℕ} → Play n → ℝ
  | _, .leaf e => e
  | _, .fork a b => win (a 0) + win (b 0)

def cost : {n : ℕ} → Play n → ℝ
  | _, .leaf e => 1/e
  | _, .fork a b => (∑ i, cost (a i)) + ∑ i, cost (b i)

def total : {n : ℕ} → Play n → ℝ
  | _, .leaf e => e
  | _, .fork a b => (∑ i, total (a i)) + ∑ i, total (b i)

def feasible : {n : ℕ} → Play n → ℝ → Prop
  | _, .leaf e, u => 0 < e ∧ e ≤ u
  | _, .fork a b, u => (∀ i, feasible (a i) u) ∧ (∀ i, feasible (b i) (u - win (a 0)))

def greedy : {n : ℕ} → Play n → Prop
  | _, .leaf _ => True
  | _, .fork a b => (∀ i, greedy (a i)) ∧ (∀ i, greedy (b i)) ∧
      (∀ i, win (a i) ≤ win (a 0)) ∧ (∀ i, win (b i) ≤ win (b 0))

theorem sum4 {f : Fin 4 → ℝ} {k : ℝ} (h : ∀ i, f i ≤ k) :
    ∑ i, f i ≤ 4*k := by
  simpa using (sum_le_sum (s := univ) (g := fun _ => k) (fun i _ => h i))

theorem win_le {g : Play n} {u : ℝ} (h : g.feasible u) : g.win ≤ u := by
  induction g generalizing u with
  | leaf e => exact h.2
  | fork a b ia ib =>
    rw [feasible] at h
    rw [win]
    linarith [ib 0 (h.2 0)]

theorem mass_le {g : Play n} (h : g.greedy) : g.total ≤ ((2:ℝ)^n)^2 * g.win := by
  induction g with
  | leaf e => simp [total,win]
  | @fork n a b ia ib =>
    rw [greedy] at h
    have x := sum4 (f := fun i => (a i).total) (k := ((2:ℝ)^n)^2*(a 0).win)
      (fun i => (ia i (h.1 i)).trans (mul_le_mul_of_nonneg_left (h.2.2.1 i) (by positivity)))
    have y := sum4 (f := fun i => (b i).total) (k := ((2:ℝ)^n)^2*(b 0).win)
      (fun i => (ib i (h.2.1 i)).trans (mul_le_mul_of_nonneg_left (h.2.2.2 i) (by positivity)))
    rw [total, win, pow_succ (2:ℝ) n]
    linarith

theorem tangent {g : Play n} {u : ℝ} (h : g.feasible u) (z : ℝ) :
    2*z*((2:ℝ)^n)^3 ≤ g.cost + z^2*g.total := by
  induction g generalizing u with
  | leaf e =>
    rw [feasible] at h
    have he := h.1
    simp only [pow_zero,one_pow,mul_one,cost,total]
    field_simp
    nlinarith [sq_nonneg (z*e-1)]
  | @fork n a b ia ib =>
    rw [feasible] at h
    have x := sum_le_sum (s := univ) (fun i _ => ia i (h.1 i))
    have y := sum_le_sum (s := univ) (fun i _ => ib i (h.2 i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      sum_add_distrib, ← mul_sum] at x y
    rw [total,cost,pow_succ (2:ℝ) n]
    linarith

theorem forcing (g : Play n) (h : g.feasible 1) (hg : g.greedy) :
    ((2:ℝ)^n)^4 ≤ g.cost := by
  have w := win_le h
  have m := (mass_le hg).trans (mul_le_mul_of_nonneg_left w (sq_nonneg _))
  have t := tangent h ((2:ℝ)^n)
  nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg ((2:ℝ)^n))]

theorem feasible_mono {g : Play n} {u v : ℝ} (h : g.feasible u) (hu : u ≤ v) :
    g.feasible v := by
  induction g generalizing u v with
  | leaf e => exact ⟨h.1, h.2.trans hu⟩
  | fork a b ia ib =>
    rw [feasible] at h ⊢
    exact ⟨fun i => ia i (h.1 i) hu, fun i => ib i (h.2 i) (by linarith)⟩

def replaceFirst (a : Fin 4 → Play n) (g : Play n) (i : Fin 4) :=
  if i = 0 then g else a i

theorem replace_price (a : Fin 4 → Play n) (g : Play n) :
    ∑ i, (replaceFirst a g i).cost = (∑ i, (a i).cost) + g.cost - (a 0).cost := by
  simp [Fin.sum_univ_succ,replaceFirst]
  ring

/-- Capping the chosen history changes only one branch in each half. -/
theorem cap {g : Play n} {u : ℝ} (h : g.feasible u) (t : ℝ) (ht : 0 < t) :
    ∃ b : Play n, b.feasible u ∧ b.win ≤ g.win ∧ b.win ≤ (2:ℝ)^n*t ∧
        b.cost ≤ g.cost + (2:ℝ)^n/t := by
  induction g generalizing u with
  | leaf e =>
    rw [feasible] at h
    refine ⟨leaf (min e t), ⟨lt_min h.1 ht, (min_le_left _ _).trans h.2⟩, min_le_left _ _, ?_, ?_⟩
    · simp [win]
    · simp only [cost,pow_zero]
      rcases le_total e t with h'|h'
      · rw [min_eq_left h']
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h']
        exact le_add_of_nonneg_left (div_nonneg (by norm_num) h.1.le)
  | @fork n a b ia ib =>
    rw [feasible] at h
    obtain ⟨l,fl,wl,tl,cl⟩ := ia 0 (h.1 0)
    obtain ⟨r,fr,wr,tr,cr⟩ := ib 0 (h.2 0)
    have F : ∀ i, (replaceFirst a l i).feasible u := by
      intro i
      unfold replaceFirst
      split
      · exact fl
      · exact h.1 i
    have G : ∀ i, (replaceFirst b r i).feasible (u-l.win) := by
      intro i
      apply feasible_mono (u := u - (a 0).win) _ (by linarith)
      unfold replaceFirst
      split
      · exact fr
      · exact h.2 i
    refine ⟨fork (replaceFirst a l) (replaceFirst b r), ?_, ?_, ?_, ?_⟩
    · rw [feasible]
      exact ⟨F, by simpa only [replaceFirst, ite_true] using G⟩
    · simp only [win, replaceFirst, ite_true]
      linarith
    · simp only [win,replaceFirst,ite_true,pow_succ (2:ℝ) n]
      linarith
    · rw [cost,cost,replace_price,replace_price,pow_succ (2:ℝ) n, mul_comm _ (2:ℝ), mul_div_assoc]
      linarith

def r : ℕ → ℝ
  | 0 => 1
  | n+1 => 4*r n + ((2:ℝ)^n + 2*Real.sqrt (r n))^2

theorem rpos (n : ℕ) : 0 < r n := by
  induction n with
  | zero => simp [r]
  | succ n ih => rw [r]; positivity

/-- Feasible assignment on the selected tree for every initial capacity. -/
theorem offline (n : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ g : Play n, g.feasible u ∧ g.cost ≤ r n/u := by
  induction n generalizing u with
  | zero => exact ⟨leaf u, ⟨hu, le_rfl⟩, by simp [r,cost]⟩
  | succ n ih =>
    obtain ⟨g,hg,cg⟩ := ih u hu
    let d := (2:ℝ)^n
    let z := Real.sqrt (r n)
    have hd : 0 < d := by unfold d; positivity
    have hz : 0 < z := Real.sqrt_pos_of_pos (rpos n)
    have hz2 : z^2 = r n := Real.sq_sqrt (rpos n).le
    let t := u/(d+2*z)
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨l,fl,_,wl,cl⟩ := cap hg t ht
    have eq : u-d*t = 2*z*t := by unfold t; field_simp; ring
    obtain ⟨b,fb,cb⟩ := ih (2*z*t) (by positivity)
    let a := fun _ : Fin 4 => g
    refine ⟨fork (replaceFirst a l) (fun _ => b), ?_, ?_⟩
    · rw [feasible]
      constructor
      · intro i
        unfold replaceFirst
        split
        · exact fl
        · exact hg
      · intro i
        simp only [replaceFirst, ite_true]
        apply feasible_mono fb
        change l.win ≤ d*t at wl
        linarith
    · rw [cost,replace_price]
      simp only [a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have calcCost : r (n+1)/u = 4*(r n/u) + d/t + 4*(r n/(2*z*t)) := by
        rw [r]
        change (4*r n + (d + 2*z)^2)/u = _
        rw [← hz2]
        unfold t
        field_simp
        ring
      rw [calcCost]
      change l.cost ≤ g.cost + d/t at cl
      linarith

theorem offline_root (n : ℕ) :
    Real.sqrt (r n) + 11/9 * (2:ℝ)^n ≤
      20/9 * (2:ℝ)^n * Real.sqrt ((2:ℝ)^n) := by
  induction n with
  | zero => norm_num [r]
  | succ n ih =>
    have a := Real.sq_sqrt (rpos n).le
    have b := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have c : (31:ℝ)/22 ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have d : (0:ℝ) ≤ 2^n := by positivity
    have step : Real.sqrt (r (n+1)) ≤
        2*Real.sqrt 2*Real.sqrt (r n) + 2^n := by
      rw [Real.sqrt_le_left (by positivity), r]
      have f := mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ Real.sqrt 2 by linarith))
        (mul_nonneg (Real.sqrt_nonneg (r n)) d)
      nlinarith [congrArg (fun x : ℝ => x * (Real.sqrt (r n))^2) b]
    rw [pow_succ (2:ℝ) n, Real.sqrt_mul d]
    linarith [mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg 2),
      mul_le_mul_of_nonneg_right c d]

theorem r_le (n : ℕ) : r n ≤ 5*((2:ℝ)^n)^3 := by
  have h := offline_root n
  have h' : Real.sqrt (r n) ≤ 20/9 * (2:ℝ)^n * Real.sqrt ((2:ℝ)^n) :=
    le_trans (le_add_of_nonneg_right (by positivity)) h
  have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rw [Real.sq_sqrt (rpos n).le,mul_pow,Real.sq_sqrt (by positivity)] at k
  linarith [show 0 ≤ ((2:ℝ)^n)^3 by positivity]

theorem separation (n : ℕ) :
    (∃ g : Play n, g.feasible 1 ∧ g.cost ≤ 5*((2:ℝ)^n)^3) ∧
    (∀ g : Play n, g.feasible 1 → g.greedy → ((2:ℝ)^n)^4 ≤ g.cost) := by
  obtain ⟨g,hg,cg⟩ := offline n 1 (by norm_num)
  exact ⟨⟨g,hg,cg.trans (by simpa using r_le n)⟩, fun g => forcing g⟩

end Play

namespace Play
/-- The greedy lower bound is attained by the constant policy. -/
theorem flat (n : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ g : Play n, g.feasible u ∧ g.greedy ∧ g.win = u ∧
       g.cost = ((2:ℝ)^n)^4/u := by
  induction n generalizing u with
  | zero => exact ⟨.leaf u, ⟨hu, le_rfl⟩, trivial, rfl, by simp [cost]⟩
  | succ n ih =>
    obtain ⟨g,hf,hg,hw,hc⟩ := ih (u/2) (by positivity)
    refine ⟨.fork (fun _ => g) (fun _ => g), ?_, ?_, ?_, ?_⟩
    · rw [feasible]
      exact ⟨fun _ => feasible_mono hf (by linarith), fun _ => feasible_mono hf (by linarith)⟩
    · rw [greedy]
      exact ⟨fun _ => hg, fun _ => hg, fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [win,hw]; ring
    · rw [cost,pow_succ (2:ℝ) n]
      simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- Each half admits a maximizing winner for any realized allocations. -/
theorem choose {n : ℕ} (g : Fin 4 → Play n) :
    ∃ i : Fin 4, ∀ j, (g j).win ≤ (g i).win := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 4)) (fun j => (g j).win) univ_nonempty
  exact ⟨i, fun j => hi j (mem_univ _)⟩
end Play

namespace Horizon

theorem labels (n : ℕ) :
    16 * (16^((2:ℕ)^n-1))^2 = 16^((2:ℕ)^(n+1)-1) := by
  have hn : 0 < (2:ℕ)^n := by positivity
  rw [← pow_mul, ← pow_succ', pow_succ 2 n]
  congr 1
  omega

theorem slots {K T D : ℕ} (hd : 0 < D) (dk : D ≤ K) (big : 2^(16*K) ≤ T) :
    2^(9*D) ≤ T / (D^3 * max 2 (16^(D-1))) := by
  have w : max 2 (16^(D-1)) ≤ 2^(4*D) := by
    apply max_le
    · exact le_trans (by decide : 2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have d : D^3 ≤ 2^(3*D) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have p : 0 < D^3 * max 2 (16^(D-1)) := Nat.mul_pos (by positivity) (lt_of_lt_of_le (by decide) (le_max_left _ _))
  apply (Nat.le_div_iff_mul_le p).mpr
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul d w)) ?_
  rw [← pow_add,← pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) big

theorem dyadic {K : ℕ} (hk : 0 < K) :
    let D := (2:ℕ)^(Nat.log 2 K)
    D ≤ K ∧ K < 2*D := by
  exact ⟨Nat.pow_log_le_self 2 hk.ne', by
    simpa [pow_succ',Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (show 1 < 2 by decide) K⟩

theorem transfer_ratio {n : ℕ} (g : Play n) (h : g.feasible 1) (sel : g.greedy)
    (A B C O : ℝ) (ha : 0 < A) (hb : 0 < B) (ho : 0 < O)
    (causal : A * g.cost ≤ C)
    (oracle : ∀ t : Play n, t.feasible 1 → O ≤ B * t.cost) :
    A*(2:ℝ)^n / (5*B) ≤ C/O := by
  obtain ⟨⟨t,ft,ct⟩,low⟩ := Play.separation n
  have z := (mul_le_mul_of_nonneg_left (low g h sel) ha.le).trans causal
  have q := (oracle t ft).trans (mul_le_mul_of_nonneg_left ct hb.le)
  apply (div_le_div_iff₀ (by positivity : 0 < 5*B) ho).mpr
  have h := mul_le_mul_of_nonneg_left q (show 0 ≤ A*(2:ℝ)^n by positivity)
  have hh := mul_le_mul_of_nonneg_right z hb.le
  linarith

/-- The proven finite comparison uses the normalized bounds in Appendix B.
    S stands for T₀ x². The analytic estimates yielding them are inputs. -/
theorem explicit_ratio {K : ℕ} (hk : 0 < K) (S C O : ℝ) (hs : 0 < S) (ho : 0 < O)
    (causal : S * (99/100)^2 * (2:ℝ)^(Nat.log 2 K) ≤ C)
    (oracle : O ≤ 40*S + S) : (K:ℝ)/100 ≤ C/O := by
  have hd : (K:ℝ) < 2*(2:ℝ)^(Nat.log 2 K) := by exact_mod_cast (dyadic hk).2
  apply (le_div_iff₀ ho).mpr
  have ht := mul_le_mul_of_nonneg_left oracle (show 0 ≤ (K:ℝ) by positivity)
  linarith [mul_lt_mul_of_pos_left hd hs, show 0 ≤ S*(2:ℝ)^(Nat.log 2 K) by positivity]

end Horizon

#print axioms Play.separation
#print axioms Play.flat
#print axioms Play.choose
#print axioms Horizon.labels
#print axioms Horizon.slots
#print axioms Horizon.transfer_ratio
#print axioms Horizon.explicit_ratio
end Roster
