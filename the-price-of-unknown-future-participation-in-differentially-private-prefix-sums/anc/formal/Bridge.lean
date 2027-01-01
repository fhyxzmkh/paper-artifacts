import Game
import Bounds

/-!
This file composes the finite tree-game proof with the analytic estimates
in the manuscript. Inputs below are ordinary hypotheses, not new axioms.
X i d is the target ratio at horizon T i and cap d.
-/
namespace Roster
open Filter Real
open scoped Topology
noncomputable section

/-- The two trace bounds use the constant schedule and the count schedule.
    a controls the event-level trace lower bound. -/
def TreeBounds (T k L a c y : ℝ) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ y ≤ C/R ∧ T*L^2 ≤ a*R ∧
    C ≤ c*L*√R*(k*√T) ∧
    C ≤ c*L*√R*(profile k L * √(T*L^2+R))

theorem trace_envelope {T k L a c y : ℝ} (t : 0 ≤ T) (h : 0 ≤ k)
    (l : 1 ≤ L) (ha : 0 < a) (hc : 0 < c) (b : TreeBounds T k L a c y) :
    y ≤ c*√(a+1)*upper k L := by
  obtain ⟨R,C,hr,hy,base,first,second⟩ := b
  have hl : 0 ≤ L := by linarith
  have hp : 0 ≤ profile k L := by
    unfold profile
    exact add_nonneg zero_le_one (le_max_left _ _)
  have sq : √(T*L^2+R) ≤ √(a+1)*√R := by
    rw [← sqrt_mul (by positivity : 0 ≤ a+1)]
    exact sqrt_le_sqrt (by linarith)
  have small : L*√T ≤ √(a+1)*√R := by
    apply le_trans _ sq
    have r := sqrt_le_sqrt (show T*L^2 ≤ T*L^2+R by linarith)
    rw [sqrt_mul t,sqrt_sq hl, mul_comm (√T)] at r
    exact r
  apply hy.trans
  rw [div_le_iff₀ hr]
  unfold upper
  rcases le_total k (L * profile k L) with e|e
  · rw [min_eq_left e]
    apply first.trans
    calc
      _ = c*k*√R*(L*√T) := by ring
      _ ≤ c*k*√R*(√(a+1)*√R) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by
        calc
          _ = c*√(a+1)*k*(√R)^2 := by ring
          _ = _ := by rw [sq_sqrt hr.le]
  · rw [min_eq_right e]
    apply second.trans
    calc
      _ ≤ c*L*√R*(profile k L * (√(a+1)*√R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq hp) (by positivity)
      _ = c*√(a+1)*(L*profile k L)*(√R)^2 := by ring
      _ = _ := by rw [sq_sqrt hr.le]

/-- Inputs remaining from the Cholesky lower certificate and the three
    offline channels. V denotes the active duration times x squared.
    n is the recursion height, so the game has D = 2^n layers. -/
def ScanBounds (n : ℕ) (y : ℝ) : Prop :=
  ∃ V C O : ℝ, 0 < V ∧ 0 < O ∧ C/O ≤ y ∧
    (∃ g : Play n, g.feasible 1 ∧ g.greedy ∧
      V*(99/100)^2*g.cost ≤ C*((2:ℝ)^n)^3) ∧
    (∀ t : Play n, t.feasible 1 →
      O ≤ V*((√((121/25)*t.cost/((2:ℝ)^n)^3) + 7/5)^2 + 1))

theorem scan_certified {K : ℕ} {y : ℝ} (hk : 0 < K)
    (cert : ScanBounds (Nat.log 2 K) y) : (K:ℝ)/100 ≤ y := by
  let n := Nat.log 2 K
  let D := (2:ℝ)^n
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨V,C,O,hv,ho,hy,⟨g,hg,sel,ac⟩,off⟩ := cert
  have bound : V*(99/100)^2*D ≤ C := by
    apply le_of_mul_le_mul_right _ (show 0 < D^3 by positivity)
    have pc : D^4 ≤ g.cost := Play.forcing g hg sel
    have k := mul_le_mul_of_nonneg_left pc (show 0 ≤ V*(99/100)^2 by positivity)
    change V*(99/100)^2*g.cost ≤ C*D^3 at ac
    linarith
  obtain ⟨⟨t,ft,ct⟩,_⟩ := Play.separation n
  have arg : (121/25)*t.cost/D^3 ≤ (123/25:ℝ)^2 := by
    apply (div_le_iff₀ (show 0 < D^3 by positivity)).mpr
    change t.cost ≤ 5*D^3 at ct
    linarith [show 0 < D^3 by positivity]
  have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 123/25)).mpr arg
  have u : (√((121/25)*t.cost/D^3)+7/5)^2+1 ≤ 41 := by
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ √((121/25)*t.cost/D^3)+7/5)
      (show √((121/25)*t.cost/D^3)+7/5 ≤ 123/25+7/5 by linarith) 2
    linarith
  have ub : O ≤ 40*V+V := by
    have o := off t ft
    apply le_trans o
    exact (mul_le_mul_of_nonneg_left u hv.le).trans_eq (by ring)
  exact (Horizon.explicit_ratio hk V C O hv ho bound ub).trans hy

/-- Conditional threshold for the supremum over a family of costs.
    Neither a K-linear lower bound nor an upper bound on that supremum
    is an input. The two interfaces above retain the analytic obligations. -/
theorem main_threshold (K T : ℕ → ℕ) (X : ℕ → ℕ → ℝ)
    (grow : Tendsto (fun i => (K i : ℝ)) atTop atTop) (ht : ∀ i, 0 < T i)
    (base : ∀ i, 1 ≤ X i (K i)) (mono : ∀ i, Monotone (X i))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (trees : ∀ i, ∃ S : Set ℝ, IsLUB S (X i (K i)) ∧
      ∀ y ∈ S, TreeBounds (T i) (clipped (K i) (T i)) (depth (T i)) a c y)
    (scans : ∀ i d : ℕ, 0 < d → d ≤ T i →
      2^(9*(2^(Nat.log 2 d))) ≤
        T i / ((2^(Nat.log 2 d))^3 * max 2 (16^(2^(Nat.log 2 d)-1))) →
      ScanBounds (Nat.log 2 d) (X i d)) :
    (∀ᶠ i in atTop, X i (K i) ≤ c*√(a+1) * (K i : ℝ)) ∧
    (linear K (fun i => X i (K i)) ↔ linear K (fun i => log (T i : ℝ))) := by
  refine price_iff K T X grow ht base mono ?_ (c*√(a+1)) (by positivity) ?_
  · intro i d hd big
    have h := (Horizon.dyadic hd).1
    have le : d ≤ T i := by
      apply le_trans _ big
      exact (show d ≤ 2^d from Nat.lt_two_pow_self.le).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact scan_certified hd (scans i d hd le (Horizon.slots (by positivity) h big))
  · apply Eventually.of_forall
    intro i
    obtain ⟨S,hS,tree⟩ := trees i
    apply hS.2
    intro y hy
    exact trace_envelope (by positivity) (by unfold clipped; positivity)
      (by unfold depth; simp) ha hc (tree y hy)

#print axioms scan_certified
#print axioms trace_envelope
#print axioms main_threshold
end
end Roster
