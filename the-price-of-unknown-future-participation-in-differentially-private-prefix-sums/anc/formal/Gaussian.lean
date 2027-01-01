import Covariance
import FourRows

/-! A roster family has a common scan layout. Only the active labels
    depend on the path. All columns and time coordinates are finite. -/
open Finset Filter Real
noncomputable section
namespace Roster.Scan
variable {T m w : ℕ} {σ α : Type}

structure Family (α σ : Type) (T m w : ℕ) where
  L : α → Layout σ T m w
  clock : ∀ p q a, (L p).start a = (L q).start a

def trace (B : Mat T) := ∑ t, B t t
def weight (m w p : ℕ) : ℝ := ((m:ℝ)+1)*w*(p:ℝ)^2
def level (m : ℕ) := Nat.log 4 m

namespace Family
variable (F : Family α σ T m w) [Fintype σ]

def same (x y : α) (a : σ) : Prop :=
  ∀ b, (F.L x).start b ≤ (F.L x).start a → (F.L x).labels b = (F.L y).labels b

def Admissible (e : α → σ → ℝ) : Prop :=
  (∀ x a, 0 < e x a) ∧
  (∀ x o, ∑ a ∈ (F.L x).visits o, e x a ≤ 1) ∧
  (∀ x y a, F.same x y a → e x a = e y a)

def Policy (B : α → Mat T) : Prop :=
  (∀ x, (F.L x).Gaussian (B x)) ∧
  (∀ x y a, F.same x y a → ∀ i j : Fin T,
    i.val < (F.L x).start a + (m+1)*w → j.val < (F.L x).start a + (m+1)*w →
    B x i j = B y i j)

/-- Every private policy, even with arbitrary temporal correlations, induces
    one causal allocation on the entire family, with a trace bound on every path. -/
theorem transfer (B : α → Mat T) (policy : F.Policy B) (hm : 4 ≤ m) :
    ∃ e, F.Admissible e ∧ ∀ x,
      weight m w (level m) * (∑ a, 1 / e x a) ≤ 1024 * trace (B x) := by
  let p := level m
  have hp : 0 < p := Nat.log_pos (by decide) hm
  have big : 4^p ≤ m := Nat.pow_log_le_self 4 (by omega)
  have fit : m < 4^(p+1) := Nat.lt_pow_succ_log_self (by decide) m
  let b := (((m:ℝ)+1)*p/32)^2
  have hb : 0 < b := by unfold b; positivity
  have lb : PrefixLB T m b := scan_scale hp big fit
  let A := fun x => ((F.L x).whiten (policy.1 x)).choose
  have eq (x : α) : cov (A x).H = B x :=
    ((F.L x).whiten (policy.1 x)).choose_spec.1
  have pr (x : α) : (F.L x).Private (A x) :=
    ((F.L x).whiten (policy.1 x)).choose_spec.2
  refine ⟨fun x => (F.L x).charge (A x) b, ⟨?_,?_,?_⟩,?_⟩
  · exact fun x => (F.L x).positive (A x) hb lb
  · exact fun x => (F.L x).budget (A x) (pr x) hb lb
  · intro x y a h
    have c := (F.L x).causal (A x) (A y) a b (by
      intro t ht
      rw [eq,eq]
      exact policy.2 x y a h t t ht ht)
    apply c.trans
    simp only [Layout.charge,Layout.spend, Layout.rows,F.clock x y a]
  · intro x
    have h := (F.L x).trace_bound (A x) hb lb
    rw [eq] at h
    have e : weight m w (level m) = 1024*((w:ℝ)*b/((m:ℝ)+1)) := by
      unfold weight b p
      field_simp
      ring
    rw [e,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

def Hard (h : ℕ) : Prop :=
  ∀ e, F.Admissible e → ∃ x : α, ∃ g : Play h,
    g.feasible 1 ∧ g.greedy ∧ g.cost ≤ ∑ a, 1/e x a

theorem forced_trace (B : α → Mat T) (policy : F.Policy B) (hm : 4 ≤ m)
    {h : ℕ} (hard : F.Hard h) :
    ∃ x, weight m w (level m) * ((2:ℝ)^h)^4 ≤ 1024 * trace (B x) := by
  obtain ⟨e,ad,c⟩ := F.transfer B policy hm
  obtain ⟨x,g,fe,gre,co⟩ := hard e ad
  exact ⟨x, (mul_le_mul_of_nonneg_left ((Play.forcing g fe gre).trans co)
    (by unfold weight; positivity)).trans (c x)⟩

end Family

def volume (h m w : ℕ) := weight m w (level m) * ((2:ℝ)^h)^3

/-- External inputs are separated by role. The family has an allocation
    selection property, and B is a private policy with a trace cap.
    The last field is an upper estimate for the offline channels. -/
def Instance (T h m w : ℕ) (y : ℝ) : Prop :=
  ∃ (r : ℕ) (F : Family (Fin r) (Fin ((2^h)^3)) T m w)
      (B : Fin r → Mat T) (C O : ℝ),
    F.Hard h ∧ F.Policy B ∧ (∀ x, trace (B x) ≤ C) ∧
    0 < O ∧ C/O ≤ y ∧
    ∀ t : Play h, t.feasible 1 →
      O ≤ volume h m w * ((√((121/25)*t.cost/((2:ℝ)^h)^3) + 7/5)^2 + 1)

/-- The conservative constant 1024 comes from the four-row proof.
    The transfer no longer assumes a lower bound on any policy trace. -/
theorem instance_scan {h : ℕ} {y : ℝ} (hm : 4 ≤ m) (hw : 0 < w)
    (input : Instance T h m w y) : ScanBounds h (1024*y) := by
  obtain ⟨r,F,B,C,O,hard,pol,cost,ho,ratio,off⟩ := input
  obtain ⟨e,ad,charge⟩ := F.transfer B pol hm
  obtain ⟨x,g,fe,gre,co⟩ := hard e ad
  have hp : 0 < level m := Nat.log_pos (by decide) hm
  have hv : 0 < weight m w (level m) := by unfold weight; positivity
  have hd : 0 < ((2:ℝ)^h)^3 := by positivity
  have tg := (mul_le_mul_of_nonneg_left co hv.le).trans
    ((charge x).trans (mul_le_mul_of_nonneg_left (cost x) (by norm_num)))
  have nn := (show (0:ℝ) ≤ ((2:ℝ)^h)^4 by positivity).trans (Play.forcing g fe gre)
  have cu : weight m w (level m)*(99/100)^2*g.cost ≤ 1024*C := by
    linarith [mul_nonneg hv.le nn]
  refine ⟨volume h m w, 1024*C,O,mul_pos hv hd,ho,?_,⟨g,fe,gre,?_⟩,off⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ratio (by norm_num)
  · unfold volume
    linarith only [mul_le_mul_of_nonneg_right cu hd.le]

def width (h : ℕ) := max 2 (16^(2^h-1) : ℕ)
def count (T h : ℕ) := T / ((2^h)^3 * width h)
def Source (T d : ℕ) (y : ℝ) :=
  let h := Nat.log 2 d
  Instance T h (count T h - 1) (width h) y

theorem finite_price {d : ℕ} {y : ℝ} (hd : 0 < d) (big : 2^(16*d) ≤ T)
    (input : Source T d y) : (d:ℝ)/102400 ≤ y := by
  let h := Nat.log 2 d
  have dp : 0 < (2:ℕ)^h := by positivity
  have many : 2^(9*2^h) ≤ count T h := Horizon.slots dp (Horizon.dyadic hd).1 big
  have mm : 2^9 ≤ count T h := (Nat.pow_le_pow_right (by decide) (show 9 ≤ 9*2^h by omega)).trans many
  have hm : 4 ≤ count T h - 1 := by omega
  have hw : 0 < width h := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have a := scan_certified hd (instance_scan hm hw input)
  linarith

/-- Version of Roster.main_threshold whose lower interface takes actual
    covariance matrices, not a bound on the cost of an extracted play. -/
theorem covariance_threshold (K T : ℕ → ℕ) (X : ℕ → ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop) (ht : ∀ i, 0 < T i)
    (base : ∀ i, 1 ≤ X i (K i)) (mono : ∀ i, Monotone (X i))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (trees : ∀ i, ∃ S : Set ℝ, IsLUB S (X i (K i)) ∧
      ∀ y ∈ S, TreeBounds (T i) (clipped (K i) (T i)) (depth (T i)) a c y)
    (inputs : ∀ i d : ℕ, 0 < d → 2^(16*d) ≤ T i → Source (T i) d (X i d)) :
    (∀ᶠ i in atTop, X i (K i) ≤ c*√(a+1) * (K i : ℝ)) ∧
    (linear K (fun i => X i (K i)) ↔ linear K (fun i => log (T i : ℝ))) := by
  refine threshold K T _ grow ht (1/3276800) (c*√(a+1)) (by norm_num) (by positivity) ?_ ?_
  · apply Eventually.of_forall
    intro i
    have b : 1 ≤ 1024 * X i (K i) := by linarith [base i]
    have z : Monotone (fun d => 1024 * X i d) :=
      fun d l hd => mul_le_mul_of_nonneg_left (mono i hd) (by norm_num)
    have e := from_finite (fun d => 1024 * X i d) (ht i) b z (by
      intro d hd big
      linarith [finite_price hd big (inputs i d hd big)])
    linarith
  · apply Eventually.of_forall
    intro i
    obtain ⟨S,hS,tree⟩ := trees i
    apply hS.2
    intro y hy
    exact trace_envelope (by positivity) (by unfold clipped; positivity)
      (by unfold depth; simp) ha hc (tree y hy)

#print axioms Family.transfer
#print axioms Family.forced_trace
#print axioms instance_scan
#print axioms finite_price
#print axioms covariance_threshold
end Roster.Scan
