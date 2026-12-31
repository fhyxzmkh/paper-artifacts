import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Audit
set_option maxHeartbeats 2000000
variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

def total (w : I → Bool → ℝ) : ℝ := ∑ b : I → Bool, ∏ i, w i (b i)
def update (w : I → Bool → ℝ) (i : I) (v : Bool → ℝ) :=
  fun j b => if j = i then w j b * v b else w j b

lemma total_prod (w : I → Bool → ℝ) : total w = ∏ i, ∑ b, w i b :=
  (Fintype.prod_sum w).symm

lemma split (w : I → Bool → ℝ) (i : I) (v : Bool → ℝ)
    (fresh : ∑ b, w i b = 1) :
    total (update w i v) = total w * ∑ b, w i b * v b := by
  rw [total_prod,total_prod,← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul univ (fun j => ∑ b, w j b) (mem_univ i),fresh,mul_one]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [update,(mem_erase.mp hj).1]
  · simp [update]

def term (p q : ℝ) := p * Real.log (p/q)
def rel (p q : Y → ℝ) := ∑ y, term (p y) (q y)
def Law (p : Y → ℝ) := (∀ y, 0 < p y) ∧ ∑ y, p y = 1

lemma chain {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q : Y → ℝ} (hp : Law p) (hq : Law q) :
    (∑ y, term (a*p y) (b*q y)) = term a b + a*rel p q := by
  unfold term rel
  simp only [term]
  calc
    _ = ∑ y, (a*Real.log (a/b)*p y + a*(p y*Real.log (p y/q y))) := by
      apply sum_congr rfl
      intro y _
      rw [show a*p y/(b*q y) = a/b*(p y/q y) by ring,
          Real.log_mul (div_pos ha hb).ne' (div_pos (hp.1 y) (hq.1 y)).ne']
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hp.2,mul_one]

-- The branches contain only visible outcomes. Y may include a table or subset
-- choice at a common node. No branch for a private mark exists.
inductive Tree (I Y : Type) where
  | leaf
  | common (p : Y → ℝ) (next : Y → Tree I Y)
  | ask (i : I) (p : Y → ℝ) (q : Y → Bool → ℝ) (next : Y → Tree I Y)

def avg (prior : I → Bool → ℝ) (i : I) (q : Y → Bool → ℝ) (y : Y) :=
  ∑ b, prior i b * q y b

def Valid (prior : I → Bool → ℝ) : Tree I Y → Finset I → Prop
  | .leaf, _ => True
  | .common p next, s => Law p ∧ ∀ y, Valid prior (next y) s
  | .ask i p q next, s => i ∈ s ∧ Law p ∧ Law (avg prior i q) ∧
      (∀ b, (∑ y, q y b) = 1 ∧ ∀ y, 0 ≤ q y b) ∧
      ∀ y, Valid prior (next y) (s.erase i)

-- Sum of leaf KL terms. The alternative path mass is c times a sum over
-- all ORIGINAL masks, after multiplying in all likelihoods along that path.
def leaves : Tree I Y → ℝ → ℝ → (I → Bool → ℝ) → ℝ
  | .leaf, a, c, w => term a (c*total w)
  | .common p next, a, c, w => ∑ y, leaves (next y) (a*p y) (c*p y) w
  | .ask i p q next, a, c, w => ∑ y, leaves (next y) (a*p y) c (update w i (q y))

def charge (prior : I → Bool → ℝ) : Tree I Y → ℝ
  | .leaf => 0
  | .common p next => ∑ y, p y * charge prior (next y)
  | .ask i p q next => rel p (avg prior i q) + ∑ y, p y * charge prior (next y)

theorem telescope (prior : I → Bool → ℝ) (norm : ∀ i, ∑ b, prior i b = 1)
    (t : Tree I Y) (s : Finset I) (ok : Valid prior t s)
    (a c : ℝ) (w : I → Bool → ℝ) (fresh : ∀ j ∈ s, w j = prior j)
    (ha : 0 < a) (hb : 0 < c*total w) :
    leaves t a c w = term a (c*total w) + a*charge prior t := by
  induction t generalizing a c w s with
  | leaf => simp [leaves,charge]
  | common p next ih =>
    rw [Valid] at ok
    rw [leaves,charge]
    have step (y) : leaves (next y) (a*p y) (c*p y) w =
        term (a*p y) (c*total w*p y) + a*p y*charge prior (next y) := by
      have eq : c*p y*total w = c*total w*p y := by ring
      rw [ih y s (ok.2 y) _ _ _ fresh (mul_pos ha (ok.1.1 y))
        (eq.symm ▸ mul_pos hb (ok.1.1 y) : 0 < c*p y*total w),eq]
    simp_rw [step]
    rw [sum_add_distrib,chain ha hb ok.1 ok.1]
    have z : rel p p = 0 := sum_eq_zero fun y _ => by simp [term,div_self (ok.1.1 y).ne']
    rw [z,mul_zero,add_zero,mul_sum]
    simp only [mul_assoc]
  | ask i p q next ih =>
    rw [Valid] at ok
    obtain ⟨hi,hp,hq,_,hv⟩ := ok
    rw [leaves,charge]
    have step (y) : leaves (next y) (a*p y) c (update w i (q y)) =
        term (a*p y) (c*total w*avg prior i q y) + a*p y*charge prior (next y) := by
      have eq : c*total (update w i (q y)) = c*total w*avg prior i q y := by
        rw [split w i _ (by rw [fresh i hi,norm]),fresh i hi,← mul_assoc]; rfl
      have fr (j) (hj : j ∈ s.erase i) : update w i (q y) j = prior j := by
        funext b
        rw [update,ite_eq_right (mem_erase.mp hj).1,fresh j (mem_erase.mp hj).2]
      rw [ih y _ (hv y) _ _ _ fr (mul_pos ha (hp.1 y)) (by rw [eq]; exact mul_pos hb (hq.1 y)),eq]
    simp_rw [step]
    rw [sum_add_distrib,chain ha hb hp hq,mul_add,mul_sum]
    simp only [mul_assoc,add_assoc]

theorem marked_chain (prior : I → Bool → ℝ) (norm : ∀ i, ∑ b, prior i b = 1)
    (t : Tree I Y) (ok : Valid prior t univ) :
    leaves t 1 1 prior = charge prior t := by
  have one : total prior = 1 := by rw [total_prod]; exact prod_eq_one fun i _ => norm i
  rw [telescope prior norm t univ ok 1 1 prior (fun _ _ => rfl) one_pos (by rw [one]; norm_num)]
  simp [one,term]

#print axioms marked_chain



-- An arbitrary prefix likelihood can reweight old coordinates. None of
-- its arguments is a fresh coordinate. The new block may depend on prefix.
theorem fresh_block {A B : Type} [Fintype A] [Fintype B]
    (old history : A → ℝ) (new test : B → ℝ) (hn : ∑ b, new b = 1)
    (pos : 0 < ∑ a, old a * history a) :
    (∑ a, ∑ b, old a * new b * history a * test b) /
      (∑ a, ∑ b, old a * new b * history a) = ∑ b, new b * test b := by
  have e (a : A) (b : B) : old a * new b * history a = old a * history a * new b := by ring
  simp_rw [e,mul_assoc (old _ * history _) (new _),← mul_sum,hn,mul_one]
  rw [← sum_mul,mul_div_cancel_left₀ _ pos.ne']

section Color
variable {C : Type} [Fintype C] [DecidableEq C] {X : C → Type} [∀ i, Fintype (X i)]
def prob (w : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, w i (x i)
def count (hit : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∑ i, hit i (x i)

lemma norm_prod (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ b, w i b = 1) :
    ∑ x, prob w x = 1 := by
  unfold prob
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => hn i

-- Entire block for one qualifying color. Its hit is one iff all flags are true.
theorem all_erased {J : Type} [Fintype J] [DecidableEq J] (ρ : ℝ)
    (w : J → Bool → ℝ) (ht : ∀ j, w j true = ρ) :
    (∑ x : J → Bool, (∏ j, w j (x j)) * (if x = (fun _ => true) then (1:ℝ) else 0))
      = ρ ^ Fintype.card J := by
  simp [ht]

lemma laplace (w hit : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ b, w i b = 1) (bit : ∀ i b, hit i b = 0 ∨ hit i b = 1)
    (ν : ℝ) (mean : ν ≤ ∑ i, ∑ b, w i b * hit i b) :
    (∑ x, prob w x * Real.exp (-count hit x)) ≤ Real.exp (-(5/8)*ν) := by
  classical
  have one : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_gt_d9]
  have single (i) : (∑ b, w i b * Real.exp (-hit i b)) ≤
      Real.exp (-(5/8)*(∑ b, w i b*hit i b)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [mul_sum,← hn i,← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rcases bit i b with h|h
    · rw [h]; simp
    · rw [h]; nlinarith [mul_le_mul_of_nonneg_left one (hw i b)]
  calc
    _ = ∏ i, ∑ b, w i b * Real.exp (-hit i b) := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro x _
      unfold prob count
      rw [← sum_neg_distrib,Real.exp_sum,prod_mul_distrib]
    _ ≤ ∏ i, Real.exp (-(5/8)*(∑ b, w i b*hit i b)) := by
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun b _ =>
        mul_nonneg (hw i b) (Real.exp_pos _).le) (fun i _ => single i)
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum]; apply Real.exp_le_exp.mpr
      linarith

-- choose is the chance of a specified color for fixed flags. The two
-- assumptions allow any rule bounded by uniform choice, including zero.
theorem color (w hit : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ b, w i b = 1) (bit : ∀ i b, hit i b = 0 ∨ hit i b = 1)
    (ν : ℝ) (hv : 0 < ν) (mean : ν ≤ ∑ i, ∑ b, w i b * hit i b)
    (choose : (∀ i, X i) → ℝ) (unit : ∀ x, choose x ≤ 1)
    (uniform : ∀ x, choose x * count hit x ≤ 1) :
    (∑ x, prob w x * choose x) ≤ Real.exp (-ν/8)+2/ν := by
  have u (x : ∀ i, X i) : choose x ≤ Real.exp (ν/2)*Real.exp (-count hit x)+2/ν := by
    rcases le_total (count hit x) (ν/2) with h|h
    · rw [← Real.exp_add]
      have e := Real.add_one_le_exp (ν/2 + -count hit x)
      linarith [unit x,show 0 < 2/ν by positivity]
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (le_div_iff₀ hv).mpr
      rcases le_total (choose x) 0 with v|v
      · nlinarith
      · nlinarith [uniform x,mul_le_mul_of_nonneg_left h v]
  have t := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (u x)
    (show 0 ≤ prob w x from prod_nonneg fun i _ => hw i (x i))
  simp only [mul_add,sum_add_distrib,← sum_mul,norm_prod w hn,one_mul] at t
  apply t.trans
  apply add_le_add_left
  simp_rw [mul_left_comm (prob w _) (Real.exp (ν/2)),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (laplace w hit hw hn bit ν mean) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]; linarith

#print axioms fresh_block
#print axioms all_erased
#print axioms color
end Color


theorem conditional_color {A C : Type} [Fintype A] [Fintype C] [DecidableEq C]
    {X : C → Type} [∀ i, Fintype (X i)]
    (old hist : A → ℝ) (pos : 0 < ∑ a, old a*hist a)
    (w hit : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ b, w i b = 1) (bit : ∀ i b, hit i b = 0 ∨ hit i b = 1)
    (ν : ℝ) (hv : 0 < ν) (mean : ν ≤ ∑ i, ∑ b, w i b * hit i b)
    (choose : (∀ i, X i) → ℝ) (unit : ∀ x, choose x ≤ 1)
    (uniform : ∀ x, choose x * count hit x ≤ 1) :
    (∑ a, ∑ x, old a * prob w x * hist a * choose x) /
      (∑ a, ∑ x, old a * prob w x * hist a) ≤ Real.exp (-ν/8)+2/ν := by
  rw [fresh_block old hist (prob w) choose (norm_prod w hn) pos]
  exact color w hit hw hn bit ν hv mean choose unit uniform

theorem drop {C : Type} [Fintype C] [DecidableEq C] {X : C → Type} [∀ i, Fintype (X i)]
    (w hit : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ b, w i b = 1) (bit : ∀ i b, hit i b = 0 ∨ hit i b = 1)
    (ν : ℝ) (mean : ν ≤ ∑ i, ∑ b, w i b * hit i b) :
    (∑ x, prob w x * (if count hit x = 0 then (1:ℝ) else 0)) ≤ Real.exp (-ν) := by
  classical
  let miss := fun i (b : X i) => 1 - hit i b
  have nn (i) (b : X i) : 0 ≤ miss i b := by unfold miss; rcases bit i b with h|h <;> linarith
  have single (i) : (∑ b, w i b * miss i b) ≤ Real.exp (-(∑ b, w i b*hit i b)) := by
    simp only [miss,mul_sub,mul_one,sum_sub_distrib,hn]
    linarith [Real.add_one_le_exp (-(∑ b, w i b*hit i b))]
  calc
    _ ≤ ∏ i, ∑ b, w i b * miss i b := by
      rw [Fintype.prod_sum]
      apply sum_le_sum
      intro x _
      rw [prod_mul_distrib]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hw i (x i))
      split
      next z =>
        have zero : ∀ i, hit i (x i) = 0 := by
          intro i
          have h := single_le_sum (f := fun j => hit j (x j))
            (fun j _ => by rcases bit j (x j) with e|e <;> linarith) (mem_univ i)
          unfold count at z
          rcases bit i (x i) with e|e <;> linarith
        simp [miss,zero]
      next => exact prod_nonneg fun i _ => nn i _
    _ ≤ ∏ i, Real.exp (-(∑ b, w i b*hit i b)) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => mul_nonneg (hw i b) (nn i b)) (fun i _ => single i)
    _ ≤ _ := by
      rw [← Real.exp_sum,sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg mean)

#print axioms conditional_color
#print axioms drop

-- The visible simulator has no argument for an honest instruction.
section Terminal
variable {T K : Type} [Fintype T] [Nonempty T]

def tilt (z α : ℝ) (light : T → Bool) (p : I → T → ℝ)
    (m : I → Bool) (X : I → T → ℝ) (t : T) :=
  if light t then ∏ i, (1+z*(if m i then X i t else 0))/(1+z*α*p i t) else 1

def visible (z α : ℝ) (light : T → Bool) (p : I → T → ℝ)
    (m : I → Bool) (own : {i // m i = true} → T → ℝ) (t : T) :=
  if light t then ∏ i, (1+z*(if h : m i then own ⟨i,h⟩ t else 0))/(1+z*α*p i t) else 1

def post (π r : T → ℝ) (t : T) := π t*r t/(∑ u, π u*r u)

omit [DecidableEq I] [Nonempty T] in
theorem simulate (z α : ℝ) (light : T → Bool) (p : I → T → ℝ)
    (m : I → Bool) (X : I → T → ℝ) (π : T → ℝ) :
    post π (tilt z α light p m X) =
      post π (visible z α light p m (fun i => X i.val)) := by
  rfl

omit [DecidableEq I] [Nonempty T] in
theorem honest_invariant (z α : ℝ) (light : T → Bool) (p : I → T → ℝ)
    (m : I → Bool) (X X' : I → T → ℝ) (π : T → ℝ)
    (same : ∀ i, m i = true → X i = X' i) :
    post π (tilt z α light p m X) = post π (tilt z α light p m X') := by
  rw [simulate,simulate z α light p m X']
  have eq : (fun i : {i // m i = true} => X i.val) = (fun i => X' i.val) :=
    funext fun i => same i.val i.property
  rw [eq]

omit [DecidableEq I] [Nonempty T] [Fintype T] in
theorem tilt_pos {z α : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ α)
    (light : T → Bool) (p : I → T → ℝ) (hp : ∀ i t, 0 ≤ p i t)
    (m : I → Bool) (X : I → T → ℝ) (hx : ∀ i t, 0 ≤ X i t) (t : T) :
    0 < tilt z α light p m X t := by
  unfold tilt
  split
  · apply prod_pos
    intro i _
    have := hp i t
    have v : 0 ≤ (if m i then X i t else 0) := by split <;> simp [hx]
    positivity
  · exact one_pos

theorem posterior_tv (π r : T → ℝ) (hp : ∀ t, 0 < π t) (hr : ∀ t, 0 < r t) :
    Law (post π r) ∧
    (∑ t, |π t*r t-post π r t|) = |(∑ t, π t*r t)-1| := by
  let f := ∑ t, π t*r t
  have pos : 0 < f := sum_pos (fun t _ => mul_pos (hp t) (hr t)) univ_nonempty
  have pp (t) : 0 < post π r t := div_pos (mul_pos (hp t) (hr t)) pos
  have norm : ∑ t, post π r t = 1 := by
    simp only [post,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  refine ⟨⟨pp,norm⟩,?_⟩
  have e (t) : |π t*r t-post π r t| = |f-1| *post π r t := by
    have h : f*post π r t = π t*r t := mul_div_cancel₀ _ pos.ne'
    rw [← h,← sub_one_mul,abs_mul,abs_of_pos (pp t)]
  simp_rw [e,← mul_sum,norm,mul_one]
  rfl

#print axioms simulate
#print axioms honest_invariant
#print axioms tilt_pos
#print axioms posterior_tv
end Terminal
end Audit


namespace Audit
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
-- Pathwise identity for the likelihood of one particular initial mask.
theorem mask_likelihood (w : I → Bool → ℝ) (i : I) (q : Bool → ℝ) (b : I → Bool) :
    (∏ j, update w i q j (b j)) = (∏ j, w j (b j)) * q (b i) := by
  rw [← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul univ (fun j => w j (b j)) (mem_univ i),mul_assoc]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [update,(mem_erase.mp hj).1]
  · simp [update]

theorem odds_integrate (d p m : ℝ) :
    (∑ b : Bool, (if b then d/(1+d) else 1/(1+d)) * (if b then m else p))
    = (p+d*m)/(1+d) := by
  simp
  ring

-- Assigned occurrence flags are indexed by their later endpoint (a time)
-- and by occurrence id. The step gets a slice, a tie tape and the prefix.
-- The state may carry all earlier vertex outcomes and all earlier flags.
def replay {S F U : Type} (start : S) (step : ℕ → S → F → U → S)
    (flags : ℕ → F) (coins : ℕ → U) : ℕ → S
  | 0 => start
  | n+1 => step n (replay start step flags coins n) (flags n) (coins n)

theorem replay_prefix {S F U : Type} (start : S) (step : ℕ → S → F → U → S)
    (flags flags' : ℕ → F) (coins coins' : ℕ → U)
    (n : ℕ) (agree : ∀ j < n, flags j = flags' j ∧ coins j = coins' j) :
    replay start step flags coins n = replay start step flags' coins' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := agree n (Nat.lt_succ_self n)
    rw [replay,replay,ih (fun j h => agree j (Nat.lt_succ_of_lt h)),a.1,a.2]

-- An occurrence routed by the color of its earlier endpoint can never feed
-- two different blocks. A dropped endpoint can be encoded by none.
theorem routing {E C : Type} (earlierColor : E → Option C) (c d : C) (ne : c ≠ d) :
    Disjoint {e | earlierColor e = some c} {e | earlierColor e = some d} := by
  apply Set.disjoint_left.mpr
  intro e h k
  change earlierColor e = some c at h
  change earlierColor e = some d at k
  exact ne (Option.some.inj (h.symm.trans k))

-- Balancing the last screening bill. t = 2^(r-1); Z^t = g^(-2) B.
theorem hybrid {R L Z cost B m : ℝ} (t : ℕ) (ht : 1 ≤ t) (hz : 0 < Z)
    (hL : 0 < L) 
    (size : m * Z^(t-1) ≤ 4*R) (target : Z^t = cost*B) :
    m*cost*(L*B) ≤ 4*R*L*Z := by
  calc
    _ = m*L*(cost*B) := by ring
    _ = m*L*(Z^(t-1)*Z) := by rw [← target,← pow_succ,Nat.sub_add_cancel ht]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ L*Z by positivity)]

#print axioms mask_likelihood
#print axioms odds_integrate
#print axioms replay_prefix
#print axioms routing
#print axioms hybrid
end Audit

