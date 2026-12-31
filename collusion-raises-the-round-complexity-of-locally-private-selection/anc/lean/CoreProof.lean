import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Disclosure
set_option maxHeartbeats 1500000
variable {I Y : Type} [Fintype I] [Fintype Y]

def mass (q : Y → ℝ) := ∑ y, q y
def KL (f a : Y → ℝ) := ∑ y, f y * Real.log (f y / a y)
def energy (q p : Y → ℝ) := ∑ y, (p y - q y)^2 / q y
def mix (d : ℝ) (p m : Y → ℝ) := fun y => (p y + d*m y)/(1+d)

lemma point {f a q p E d l : ℝ} (hf : 0 < f) (ha : 0 < a)
    (hq : 0 < q) (hE : 0 < E) (hd : 0 < d)
    (low : q ≤ E*((1+d)*a)) (eq : (1+d)*(a-f) = (1-l)*(p-q)) :
    f * Real.log (f/a) ≤ f-a + E*(1-l)^2*((p-q)^2/q) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hf ha)) hf.le
  have big : q ≤ E*(1+d)^2*a := by
    nlinarith [mul_nonneg (show 0 ≤ E*d*(1+d) by positivity) ha.le]
  calc
    _ ≤ f*(f/a-1) := h
    _ = f-a+(a-f)^2/a := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add_right
      field_simp
      have z := mul_le_mul_of_nonneg_right big (sq_nonneg (a-f))
      have t := congrArg (fun v : ℝ => v^2) eq

      nlinarith only [z, congrArg (fun v : ℝ => E*a*v) t]

lemma spread (q : Y → ℝ) (P : I → Y → ℝ) (B : Y → ℝ)
    (hq : ∀ y, 0 < q y) (mq : mass q = 1)
    (att : ∀ y, ∃ i, B y = P i y) (h : I) {t : ℝ}
    (tv : (∑ y, max (P h y - q y) 0) ≤ t) :
    ∃ s : ℝ, 0 ≤ s ∧ mass B - 1 ≤ t+s ∧
      s^2 ≤ (∑ i, energy q (P i)) - energy q (P h) := by
  classical
  let v := fun y => max (P h y - q y) 0
  let r := fun y => max (B y - q y - v y) 0
  let s := ∑ y, r y
  have hr (y) : 0 ≤ r y := le_max_right _ _
  refine ⟨s, sum_nonneg (fun y _ => hr y), ?_, ?_⟩
  · have u : mass B ≤ mass q + (∑ y, v y) + s := by
      unfold mass
      dsimp only [s]
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by linarith [show B y-q y-v y ≤ r y from le_max_left _ _]
    change (∑ y, v y) ≤ t at tv
    linarith
  have bound (y) : r y ^ 2 / q y ≤ ∑ i ∈ univ.erase h, (P i y-q y)^2/q y := by
    have nn (i) : 0 ≤ (P i y-q y)^2/q y := div_nonneg (sq_nonneg _) (hq y).le
    obtain ⟨i, hi⟩ := att y
    by_cases c : i = h
    · subst i
      have z : r y = 0 := max_eq_right (by rw [hi]; exact sub_nonpos.mpr (le_max_left _ _))
      rw [z]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact sum_nonneg fun j _ => nn j
    apply le_trans _ (single_le_sum (f := fun j => (P j y-q y)^2/q y)
      (fun j _ => nn j) (mem_erase.mpr ⟨c,mem_univ i⟩))
    apply div_le_div_of_nonneg_right _ (hq y).le
    rcases le_total (B y-q y-v y) 0 with u|u
    · unfold r; rw [max_eq_right u]; nlinarith [sq_nonneg (P i y-q y)]
    · unfold r; rw [max_eq_left u]
      nlinarith [show 0 ≤ v y from le_max_right _ _, show B y = P i y from hi]
  have cs (y) : 2*s*r y-s^2*q y ≤ r y^2/q y := by
    apply (le_div_iff₀ (hq y)).mpr
    nlinarith [sq_nonneg (r y-s*q y)]
  have u := sum_le_sum (s := univ) fun y _ => (cs y).trans (bound y)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset Y))] at u
  change 2*s*s-s^2*mass q ≤ ∑ i ∈ univ.erase h, energy q (P i) at u
  rw [mq] at u
  linarith [sum_erase_add (univ : Finset I) (fun i => energy q (P i)) (mem_univ h)]


-- Half the ordered off-diagonal sum.
def pairs (w : I → ℝ) := ((∑ i, w i)^2 - ∑ i, (w i)^2)/2

lemma collapse (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : I)
    (mh : ∀ i, w i ≤ w h) {s t d l E : ℝ}
    (hs : s^2 ≤ (∑ i, w i) - w h) (ht : 0 < t) (he : 0 < E)
    (hl : 0 ≤ 1-l) (cut : (1-l)*t ≤ t-d+s) :
    E*(1-l)^2*(∑ i, w i) ≤ 4*E/t^2*((t-d)^2*(∑ i, w i)+pairs w) := by
  have w0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have sq : ((1-l)*t)^2 ≤ (t-d+s)^2 :=
    pow_le_pow_left₀ (mul_nonneg hl ht.le) cut 2
  have u : (1-l)^2*t^2 ≤ 2*((t-d)^2+((∑ i, w i)-w h)) := by
    nlinarith [sq_nonneg (t-d-s)]
  have v : (∑ i, (w i)^2) ≤ (∑ i, w i)*w h := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (mh i) (hw i)
  unfold pairs
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right u w0, v, mul_nonneg (sq_nonneg (t-d)) w0]

theorem near [Nonempty I] (q : Y → ℝ) (P : I → Y → ℝ)
    {E t d : ℝ} (he : 0 < E) (hd : 0 < d) (dt : d ≤ t)
    (hq : ∀ y, 0 < q y) (mq : mass q = 1)
    (mp : ∀ i, mass (P i) = 1) (low : ∀ i y, q y ≤ E*P i y)
    (tv : ∀ i, (∑ y, max (P i y-q y) 0) ≤ t) :
    ∃ (F : Y → ℝ) (M : I → Y → ℝ),
      (∀ y, 0 < F y) ∧ mass F = 1 ∧
      (∀ i y, 0 ≤ M i y) ∧ (∀ i, mass (M i) = 1) ∧
      (∑ i, KL F (mix d (P i) (M i))) ≤
       4*E/t^2*((t-d)^2*(∑ i, energy q (P i))+pairs (fun i => energy q (P i))) := by
  classical
  let w := fun i => energy q (P i)
  have hw (i) : 0 ≤ w i := sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hq y).le
  obtain ⟨h,_,mh⟩ := exists_max_image univ w univ_nonempty
  have top (y) : ∃ i, ∀ j, P j y ≤ P i y := by
    obtain ⟨i,_,u⟩ := exists_max_image univ (fun i => P i y) univ_nonempty
    exact ⟨i, fun j => u j (mem_univ j)⟩
  let B := fun y => P (top y).choose y
  have dom (i y) : P i y ≤ B y := (top y).choose_spec i
  obtain ⟨s,hs,db,ss⟩ := spread q P B hq mq (fun y => ⟨_,rfl⟩) h (tv h)
  let D := mass B - 1
  have chooseL : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l*D ≤ d ∧ (1-l)*t ≤ t-d+s := by
    by_cases c : D ≤ d
    · exact ⟨1,by norm_num,le_rfl,by simpa,by linarith⟩
    have dp : 0 < D := by linarith
    refine ⟨d/D,by positivity,(div_le_one dp).mpr (by linarith),by rw [div_mul_cancel₀ _ dp.ne'],?_⟩
    have z : 0 ≤ 1-d/D := by rw [sub_nonneg]; exact (div_le_one dp).mpr (by linarith)
    change D ≤ t+s at db
    have m := mul_le_mul_of_nonneg_left db (show 0 ≤ d/D by positivity)
    rw [div_mul_cancel₀ _ dp.ne'] at m
    nlinarith [mul_nonneg z hs]
  obtain ⟨l,l0,l1,ld,cut⟩ := chooseL
  let M := fun i y => (l*(B y-P i y)+(d-l*D)*q y)/d
  let F := fun y => (l*B y+(1-l+d-l*D)*q y)/(1+d)
  let A := fun i => mix d (P i) (M i)
  have m0 (i y) : 0 ≤ M i y := div_nonneg (add_nonneg
    (mul_nonneg l0 (sub_nonneg.mpr (dom i y)))
    (mul_nonneg (sub_nonneg.mpr ld) (hq y).le)) hd.le
  have m1 (i) : mass (M i) = 1 := by
    unfold mass M
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    change (l*(mass B-mass (P i))+(d-l*D)*mass q)*d⁻¹ = 1
    rw [mp,mq]; unfold D; field_simp; ring
  have f1 : mass F = 1 := by
    unfold mass F
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum]
    change (l*mass B+(1-l+d-l*D)*mass q)*(1+d)⁻¹ = 1
    rw [mq]; unfold D; field_simp; ring
  have pos (i y) : 0 < P i y := pos_of_mul_pos_right ((hq y).trans_le (low i y)) he.le
  have f0 (y) : 0 < F y := by
    have z := (pos h y).trans_le (dom h y)
    have u : 0 ≤ 1-l+d-l*D := by linarith
    have v := hq y
    unfold F
    rcases l0.eq_or_lt with e|e
    · rw [← e]; simp only [zero_mul,zero_add,sub_zero]; positivity
    · positivity
  refine ⟨F,M,f0,f1,m0,m1,?_⟩
  have per (i) : KL F (A i) ≤ E*(1-l)^2*w i := by
    have a1 : mass (A i) = 1 := by
      unfold mass A mix
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum]
      change (mass (P i)+d*mass (M i))*(1+d)⁻¹ = 1
      rw [mp,m1,mul_one]; exact mul_inv_cancel₀ (by positivity)
    have u (y) : F y * Real.log (F y/A i y) ≤
        F y-A i y + E*(1-l)^2*((P i y-q y)^2/q y) := by
      have v := pos i y
      have z := m0 i y
      apply point (f0 y) (by unfold A mix; positivity) (hq y) he hd
      · unfold A mix; rw [mul_div_cancel₀ _ (by positivity : 1+d ≠ 0)]
        exact (low i y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hd.le z)) he.le)
      · unfold A mix F M; field_simp; ring
    have sum := sum_le_sum (s := univ) fun y _ => u y
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at sum
    change KL F (A i) ≤ mass F - mass (A i) + E*(1-l)^2*w i at sum
    simpa only [a1,f1,sub_self,zero_add] using sum
  have out := sum_le_sum (s := univ) fun i _ => per i
  rw [← mul_sum] at out
  exact out.trans (collapse w hw h (fun i => mh i (mem_univ i)) ss (hd.trans_le dt) he (sub_nonneg.mpr l1) cut)

#print axioms near

-- The inclusion probabilities are inputs to this algebraic reduction.
theorem average {k n C e : ℝ} (hk : 0 < k) (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    (e^2*C*(k/n)+C^2/2*(k*(k-1)/(n*(n-1))))/k ≤
      C*e^2/n+C^2*((k-1)/n^2) := by
  have n0 : 0 < n := by linarith
  have n1 : 0 < n-1 := by linarith
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg C) (mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hn))]

theorem cap {H B b d N z : ℝ}
    (hh : N = H+B) (hf : b*H-1 ≤ B) (hd : 0 < d) (hb : d ≤ b)
    (hz : 1 ≤ z) (margin : 4*z*(1+b)*(1+d) ≤ N*(b-d)) :
    3*z ≤ B-N*d/(1+d) := by
  have b0 := hd.trans_le hb
  have shift : N*b/(1+b)-N*d/(1+d) ≥ 4*z := by
    field_simp
    linarith
  have f : N*b/(1+b) ≤ B+1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+b)).mpr
    rw [hh]; nlinarith
  linarith

-- Generic event transfer for the whole tape, including all adaptive decisions.
theorem fallback {Ω : Type} [Fintype Ω] (p raw legal overflow : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (same : ∀ x, overflow x = 0 → raw x = legal x)
    (bit : ∀ x, overflow x = 0 ∨ overflow x = 1)
    (hr : ∀ x, raw x ≤ 1) (hl : ∀ x, 0 ≤ legal x) :
    (∑ x, p x * raw x) ≤ (∑ x, p x * legal x) + ∑ x, p x * overflow x := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  rcases bit x with h|h
  · rw [same x h,h,add_zero]
  · linarith [hl x,hr x]

-- x and y are consecutive real mesh levels, U = R Ψ.
theorem mesh {x y n k U g : ℝ} (hx : 2 ≤ x) (hn : x-1 ≤ n)
    (hk : k ≤ y) (hu : 0 < U) (rec : y*U ≤ 4*x^2) (gap : g^2*U ≤ x) :
    0 < n ∧ (k-1)/n^2 ≤ 16/U ∧ g^2/n ≤ 2/U := by
  have pos : 0 < n := by linarith
  refine ⟨pos,?_,?_⟩
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk hu.le,
      pow_le_pow_left₀ (show 0 ≤ x by linarith) (show x ≤ 2*n by linarith) 2]
  · field_simp; linarith

theorem path {J : Type} [Fintype J] (m n k : J → ℝ)
    {g h U N S : ℝ} (hu : 0 < U) (hs : 0 < S)
    (hm : ∀ j, 0 ≤ m j) (budget : ∑ j, m j ≤ N)
    (size : ∀ j, S ≤ 2*n j)
    (pair : ∀ j, (k j-1)/(n j)^2 ≤ 16/U) (gap : ∀ j, g^2/n j ≤ 2/U) :
    (∑ j, m j*((g+h)^2/n j+(k j-1)/(n j)^2)) ≤ N*(20/U+4*h^2/S) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right budget
    (show 0 ≤ 20/U+4*h^2/S by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hm j)
  have nj : 0 < n j := by linarith [size j]
  have a : (g+h)^2/n j ≤ 2*(g^2/n j)+2*h^2/n j := by
    field_simp; nlinarith [sq_nonneg (g-h)]
  have b : 2*h^2/n j ≤ 4*h^2/S := by
    field_simp; nlinarith [mul_le_mul_of_nonneg_left (size j) (sq_nonneg h)]
  linarith [pair j,gap j,show 20/U = 2*(2/U)+16/U by ring]

theorem absorb {N U S L K C h : ℝ} (hu : 0 < U) (hs : 0 < S)
    (hl : 0 ≤ L) (hc : 0 < C) (large : 32*C*K^2 ≤ S)
    (slack : N*h^2 = K^2*L) (kl : L/4 ≤ C*(N*(20/U+4*h^2/S))) :
    U*L/(160*C) ≤ N := by
  have v : C*(N*(4*h^2/S)) ≤ L/8 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right large hl, congrArg (fun x => C*x) slack]
  have z : L/8 ≤ C*(N*(20/U)) := by linarith
  field_simp at z ⊢
  linarith

#print axioms average
#print axioms cap
#print axioms fallback
#print axioms mesh
#print axioms path
#print axioms absorb
end Disclosure


namespace Disclosure
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pairs_eq (w : I → ℝ) :
    pairs w = (∑ i, ∑ j ∈ univ.erase i, w i*w j)/2 := by
  unfold pairs
  rw [pow_two, sum_mul, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum,pow_two]
  exact sub_eq_of_eq_add (sum_erase_add univ (fun j => w i*w j) (mem_univ i)).symm

-- Unnormalized joint law on a fixed reference history. c includes the
-- likelihood of the selected table, a particular admissible subset and replies.
theorem posterior (S T : Finset I) (sub : T ⊆ S) (non : T.Nonempty)
    (prior kernel : I → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (flat : ∀ i ∈ S, prior i = a)
    (rule : ∀ i, kernel i = if i ∈ T then c else 0) :
    ∀ i ∈ T, prior i * kernel i / (∑ j, prior j * kernel j) = 1/(T.card : ℝ) := by
  have total : (∑ j, prior j * kernel j) = (T.card : ℝ)*(a*c) := by
    calc
      _ = ∑ j ∈ T, prior j * kernel j := by
        symm
        apply sum_subset (subset_univ T)
        intro j _ hj
        rw [rule,ite_eq_right hj,mul_zero]
      _ = ∑ _j ∈ T, a*c := sum_congr rfl fun j hj => by rw [flat j (sub hj),rule,ite_eq_left hj]
      _ = _ := by simp
  intro i hi
  rw [total,flat i (sub hi),rule,ite_eq_left hi]
  have ht : 0 < T.card := card_pos.mpr non
  field_simp

#print axioms pairs_eq
#print axioms posterior
end Disclosure


namespace Disclosure
-- a=4^(j-1), u=Ψ^(2^(j-1)-1), S=√R. Only inequalities
-- required of these powers are assumed. n,k may be any valid roundings.
theorem levels {a u P R S g n k : ℝ}
    (ha : 1 ≤ a) (hu : 1 ≤ u) (hp : 4 ≤ P) (hr : u^2*P ≤ R)
    (hs : 0 < S) (root : S^2 = R) (hg : g^2*(u*P) ≤ 1)
    (hn : a*R/u-1 ≤ n) (hk : k ≤ 4*a*R/(u^2*P)) :
    S ≤ 2*n ∧ (k-1)/n^2 ≤ 16/(R*P) ∧ g^2/n ≤ 2/(R*P) := by
  have u0 : 0 < u := by linarith
  have p0 : 0 < P := by linarith
  have r0 : 0 < R := by rw [← root]; positivity
  have u2 : 4*u^2 ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg u)]
  have su : u ≤ S := by nlinarith
  have sx : S ≤ a*R/u := by
    apply (le_div_iff₀ u0).mpr
    nlinarith [mul_le_mul_of_nonneg_left su hs.le, mul_le_mul_of_nonneg_right ha r0.le]
  have hx : 2 ≤ a*R/u := by nlinarith
  have stepBound : 4*a*R/(u^2*P)*(R*P) ≤ 4*(a*R/u)^2 := by
    field_simp
    nlinarith
  have gap : g^2*(R*P) ≤ a*R/u := by
    field_simp
    nlinarith
  exact ⟨by linarith,(mesh hx hn hk (by positivity) stepBound gap).2⟩
#print axioms levels
end Disclosure


namespace Disclosure
open Finset
-- Conditional final converse. The expectation and KL comparison are supplied
-- as a single inequality, not derived by a formal protocol model.
theorem converse {Ω J : Type} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (m : Ω → J → ℝ) (n k : J → ℝ)
    {g h U N S L K C : ℝ}
    (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    (hu : 0 < U) (hs : 0 < S) (hl : 0 ≤ L) (hc : 0 < C)
    (large : 32*C*K^2 ≤ S) (slack : N*h^2 = K^2*L)
    (hm : ∀ x j, 0 ≤ m x j) (budget : ∀ x, ∑ j, m x j ≤ N)
    (size : ∀ j, S ≤ 2*n j)
    (pair : ∀ j, (k j-1)/(n j)^2 ≤ 16/U) (gap : ∀ j, g^2/n j ≤ 2/U)
    (info : L/4 ≤ C*∑ x, p x * ∑ j, m x j*((g+h)^2/n j+(k j-1)/(n j)^2)) :
    U*L/(160*C) ≤ N := by
  apply absorb hu hs hl hc large slack
  apply info.trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  have bound := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (path (h := h) (m x) n k hu hs (hm x) (budget x) size pair gap) (hp x)
  rwa [← sum_mul,total,one_mul] at bound

#print axioms converse
end Disclosure

