import StrictFaces
import Vanishing

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

lemma prod_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (h : ∀ i, |x i| ≤ 1) :
    (∏ i, (1+x i)) ≤ Real.exp (∑ i, x i) := by
  rw [Real.exp_sum]
  suffices g : ∀ s : Finset ι, (∏ i ∈ s, (1+x i)) ≤ ∏ i ∈ s, Real.exp (x i) from g _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have e (j : ι) : 0 ≤ 1+x j := by linarith [(abs_le.mp (h j)).1]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (x i)]) ih
      (Finset.prod_nonneg fun j _ => e j) (Real.exp_pos _).le

lemma exp_tail {x : ℝ} (hl : 0 ≤ L) (hx : x ≤ L) :
    Real.exp x - 1 - x ≤ Real.exp L*x^2 := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at e
  rcases le_total x 0 with h|h
  · linarith only [e,mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h,
      mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hl) (sq_nonneg x)]
  · linarith only [e,mul_le_mul_of_nonneg_left e h,
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sq_nonneg x)]

lemma prod_error {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (h : ∀ i, |x i| ≤ 1)
    (hl : 0 ≤ L) (hx : (∑ i, x i) ≤ L) :
    |(∏ i, (1+x i))-1-(∑ i, x i)| ≤ Real.exp L*((∑ i, x i)^2+∑ i, x i^2) := by
  have he : 0 ≤ ∑ i, x i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply abs_le.mpr
  constructor
  · have e (s : Finset ι) : 1-(∑ i ∈ s, x i^2) ≤ ∏ i ∈ s, (1-x i^2) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.prod_insert hi]
        have ht : x i^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        have g := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht)
        linarith only [g,mul_nonneg (sq_nonneg (x i)) (Finset.sum_nonneg
          (s:=s) (f:=fun j => x j^2) fun _ _ => sq_nonneg _)]
    have g := prod_le (fun i => -x i) (fun i => by simpa using h i)
    rw [Finset.sum_neg_distrib,Real.exp_neg] at g
    have hp : 0 ≤ ∏ i, (1+x i) :=
      Finset.prod_nonneg fun i _ => by linarith [(abs_le.mp (h i)).1]
    have f := mul_le_mul_of_nonneg_left g hp
    rw [← Finset.prod_mul_distrib,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at f
    simp_rw [show ∀ z : ℝ, (1+z)*(1+ -z) = 1-z^2 from fun _ => by ring] at f
    have t := (mul_le_mul_of_nonneg_right (e Finset.univ) (Real.exp_pos _).le).trans f
    linarith only [t,Real.add_one_le_exp (∑ i,x i),mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hx) he,mul_nonneg (Real.exp_pos L).le (sq_nonneg (∑ i,x i))]
  · linarith only [prod_le x h,exp_tail hl hx,mul_nonneg (Real.exp_pos L).le he]

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def kernel (ω : ℝ) (x y : Row T) :=
  ∑ I : Finset (Fin T), Ridge.mass ω I * (walshChar I x * walshChar I y)

lemma kernel_eq (ω : ℝ) (x y : Row T) :
    kernel ω x y = (∏ j, (1+ω*(sign (x j)*sign (y j)))) - 1 - ω*Sprint.dot x y := by
  let f (j : Fin T) := ω*(sign (x j)*sign (y j))
  have he (I : Finset (Fin T)) : (∏ j ∈ I, f j) =
      (if I = ∅ then 1 else 0) + (∑ j, if I={j} then f j else 0) +
      Ridge.mass ω I * (walshChar I x * walshChar I y) := by
    by_cases hz : I = ∅
    · subst I
      simp [Ridge.mass,fun j : Fin T => (Finset.singleton_nonempty j).ne_empty.symm]
    by_cases h1 : I.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h1
      simp [Ridge.mass]
    have h2 : 2 ≤ I.card := by have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hz);omega
    have hh (j : Fin T) : I ≠ {j} := fun e => h1 (e ▸ Finset.card_singleton j)
    simp [Ridge.mass,h2,hz,hh,f,walshChar,Finset.prod_mul_distrib]
  have h := Fintype.prod_add f (fun _ => (1:ℝ))
  simp only [Finset.prod_const_one,mul_one,he,Finset.sum_add_distrib,Fintype.sum_ite_eq'] at h
  rw [Finset.sum_comm (f:=fun (I : Finset (Fin T)) j => if I={j} then f j else 0)] at h
  simp only [add_comm (f _) 1,Fintype.sum_ite_eq'] at h
  change (∏ j, (1+f j)) = 1 + (∑ j, f j) + kernel ω x y at h
  have g : ∑ j, f j = ω*Sprint.dot x y := by unfold f Sprint.dot; rw [Finset.mul_sum]
  rw [g] at h
  unfold f at h
  linarith only [h]

lemma kernel_sq (x y : Row T) (ho : 0 ≤ ω) (hu : ω ≤ 1) (hB : ω*T ≤ B) :
    kernel ω x y ^ 2 ≤ 2 * (Real.exp B)^2 * ω^4 * (Sprint.dot x y ^4 + (T:ℝ)^2) := by
  let f (j : Fin T) := ω*(sign (x j)*sign (y j))
  have he (i : Fin T) : |f i| = ω := by simp only [f,abs_mul,absS,abs_of_nonneg ho,mul_one]
  have h2 (i : Fin T) : (f i)^2 = ω^2 := by rw [← sq_abs,he]
  have h3 : ∑ j, f j = ω*Sprint.dot x y := by unfold f Sprint.dot;rw [Finset.mul_sum]
  have hx : (∑ j, f j) ≤ B := by
    rw [h3]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dot_le x y)) ho).trans hB
  have h := prod_error f (fun i => (he i).le.trans hu)
    ((mul_nonneg ho (Nat.cast_nonneg T)).trans hB) hx
  simp only [h3,h2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [kernel_eq]
  have g := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at g
  refine g.trans ?_
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (Real.exp B))
    (by positivity : 0 ≤ ω^4)) (sq_nonneg (Sprint.dot x y ^2-(T:ℝ)))]

def pairMean (Q : Channel T) (f : Row T → Row T → ℝ) :=
  ∑ x, P Q x * ∑ y, P Q y * f x y

lemma pair_mono (Q : Channel T) {f g : Row T → Row T → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    pairMean Q f ≤ pairMean Q g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y)
      (uniformAverage_nonneg Q y)) (uniformAverage_nonneg Q x)

lemma kernel_cost (Q : Channel T) (ho : 0 ≤ ω) (hu : ω ≤ 1) (hB : ω*T ≤ B) :
    pairMean Q (fun x y => kernel ω x y ^ 2) ≤
      2 * (Real.exp B)^2 * ω^4 * (fourth Q + (T:ℝ)^2) := by
  refine (pair_mono Q (fun x y => kernel_sq x y ho hu hB)).trans_eq ?_
  let c := 2 * (Real.exp B)^2 * ω^4
  have e (x : Row T) : (∑ y, P Q y * (c*(Sprint.dot x y ^4 + (T:ℝ)^2))) =
      c*((∑ y, P Q y * Sprint.dot x y ^4) + (T:ℝ)^2) := by
    simp_rw [mul_left_comm (P Q _) c,← Finset.mul_sum]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,High.total,one_mul]
  change (∑ x, P Q x * (∑ y, P Q y * (c*(Sprint.dot x y ^4 + (T:ℝ)^2)))) = _
  simp_rw [e,mul_left_comm (P Q _) c,← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,High.total,one_mul]
  rfl

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

lemma pair_cs (Q : Channel T) (f g : Row T → Row T → ℝ) :
    pairMean Q (fun x y => f x y*g x y)^2 ≤
      pairMean Q (fun x y => f x y^2) * pairMean Q (fun x y => g x y^2) := by
  let w (p : Row T × Row T) := P Q p.1 * P Q p.2
  have hw (p : Row T × Row T) : 0 ≤ w p :=
    mul_nonneg (uniformAverage_nonneg Q _) (uniformAverage_nonneg Q _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=fun p => w p*(f p.1 p.2)^2) (g:=fun p => w p*(g p.1 p.2)^2)
    (r:=fun p => w p*(f p.1 p.2*g p.1 p.2))
    (fun p _ => mul_nonneg (hw p) (by positivity)) (fun p _ => mul_nonneg (hw p) (by positivity))
    (fun _ _ => le_of_eq (by ring))
  simpa only [Fintype.sum_prod_type,w,mul_assoc,← Finset.mul_sum,pairMean] using h

open Spectral.Ridge.FilterMap
variable {τ : ℝ} {V : Scores T}
    (J : Ridge.FilterMap (P Q) V τ)

def gram (x y : Row T) := Ridge.dot (J.C (V x)) (J.C (V y))
def budget (Q : Channel T) (V : Scores T) :=
  ∑ i, Ridge.inner (P Q) (fun y => V y i) (fun y => V y i)

lemma budget_eq (Q : Channel T) (V : Scores T) :
    budget Q V = ∑ x, P Q x * norm2 (V x) := by
  unfold budget Ridge.inner
  rw [Finset.sum_comm]
  simp only [norm2,sq,Finset.mul_sum]

lemma gram_bound :
    pairMean Q (fun x y => gram J x y ^2) ≤ τ*budget Q V := by
  rw [budget_eq,Finset.mul_sum]
  unfold pairMean
  apply Finset.sum_le_sum
  intro x _
  rw [mul_left_comm τ]
  apply mul_le_mul_of_nonneg_left _ (uniformAverage_nonneg Q x)
  have he (y : Row T) : gram J x y = Ridge.image V (J.C (J.C (V x))) y := by
    unfold gram Ridge.image
    rw [← J.symmetry]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [he,norm2,sq]
  exact (J.basic (J.C (V x))).2.1.trans
    (mul_le_mul_of_nonneg_left (J.basic (V x)).1 J.pos.le)

lemma g_entry (x : Row T) (i : Fin T) :
    Ridge.image V (J.C (unit i)) x = J.C (V x) i := by
  unfold Ridge.image
  rw [← J.symmetry]
  simp [Ridge.dot,unit,mul_ite]

lemma kernel_trace (ω : ℝ) :
    (∑ i, J.higher ω i) = pairMean Q (fun x y => kernel ω x y * gram J x y) := by
  have e (i : Fin T) (I : Finset (Fin T)) :
      Ridge.mass ω I * Ridge.inner (P Q) (walshChar I) (Ridge.image V (J.C (unit i)))^2 =
        ∑ x, ∑ y, P Q x * (P Q y * (Ridge.mass ω I * (walshChar I x * walshChar I y) *
          (J.C (V x) i * J.C (V y) i))) := by
    simp only [Ridge.inner,g_entry,sq,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold higher
  simp only [e]
  let f (i : Fin T) (I : Finset (Fin T)) (x y : Row T) :=
    P Q x * (P Q y * (Ridge.mass ω I * (walshChar I x * walshChar I y) *
      (J.C (V x) i * J.C (V y) i)))
  have swap (i : Fin T) : (∑ I, ∑ x, ∑ y, f i I x y) = ∑ x, ∑ y, ∑ I, f i I x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change (∑ i, ∑ I, ∑ x, ∑ y, f i I x y) = _
  simp_rw [swap]
  unfold pairMean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [f,kernel,gram,Ridge.dot,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

theorem trace_estimate (ho : 0 ≤ ω) (hu : ω ≤ 1) (hB : ω*T ≤ B)
    (hv : budget Q V ≤ L) :
    (∑ i, J.higher ω i)^2 ≤
      (2 * (Real.exp B)^2 * ω^4 * (fourth Q + (T:ℝ)^2))*(τ*L) := by
  rw [kernel_trace]
  have g := gram_bound J
  have he : 0 ≤ pairMean Q (fun x y => gram J x y ^2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (uniformAverage_nonneg Q x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (uniformAverage_nonneg Q y) (sq_nonneg _))
  have h4 : 0 ≤ fourth Q :=
    Finset.sum_nonneg fun x _ => mul_nonneg (uniformAverage_nonneg Q x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (uniformAverage_nonneg Q y) (by positivity))
  exact (pair_cs Q (kernel ω) (gram J)).trans (mul_le_mul (kernel_cost Q ho hu hB)
    (g.trans (mul_le_mul_of_nonneg_left hv J.pos.le)) he (by positivity))

#print axioms trace_estimate
end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def unif (T : ℕ) (_ : Row T) := 1/cubeSize T
def den (v : Fin T → ℝ) (x : Row T) := ∏ i, (1+v i*sign (x i))
def col (A : Mat T) (i : Fin T) (j : Fin T) := A j i
def centered (A : Mat T) (x : Row T) (i : Fin T) := den (col A i) x - 1
def evenD (A : Mat T) (x : Row T) (i : Fin T) :=
  (centered A x i + centered A (Sprint.neg x) i)/2
def oddD (A : Mat T) (x : Row T) (i : Fin T) :=
  (centered A x i - centered A (Sprint.neg x) i)/2

lemma unif_pos (x : Row T) : 0 ≤ unif T x := (div_pos zero_lt_one (cardPos T)).le
lemma unif_one (T : ℕ) : ∑ x, unif T x = 1 := by
  unfold unif cubeSize
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (cardPos T).ne']

lemma den_pair (v w : Fin T → ℝ) :
    ∑ x, unif T x * (den v x * den w x) = ∏ i, (1+v i*w i) := by
  let f (i : Fin T) (b : Bool) := ((1+v i*sign b)*(1+w i*sign b))/2
  have e (x : Row T) : unif T x * (den v x * den w x) = ∏ i, f i (x i) := by
    have hc : cubeSize T = (2:ℝ)^T := by simp [cubeSize,Row]
    simp only [f,unif,hc,den,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  simp [f,sign]
  ring

lemma den_mass (v : Fin T → ℝ) : ∑ x, unif T x * den v x = 1 := by
  have h := den_pair v (fun _ => 0)
  simpa [den] using h

lemma den_moment (v : Fin T → ℝ) (i : Fin T) :
    ∑ x, unif T x * (den v x * sign (x i)) = v i := by
  let w (j : Fin T) := if j=i then (1:ℝ) else 0
  have he (x : Row T) : den w x = 1+sign (x i) := by
    unfold den
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _ hj; simp [w,hj]
    · simp
  have h := den_pair v w
  have h1 : (∏ j, (1+v j * w j)) = 1+v i := by
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _ hj; simp [w,hj]
    · simp
  rw [h1] at h
  simp only [he,mul_add,mul_one,Finset.sum_add_distrib,den_mass] at h
  linarith

lemma rev_invol (x : Row T) : Sprint.neg (Sprint.neg x) = x := by funext i;simp [Sprint.neg]

lemma even_mass (A : Mat T) (i : Fin T) :
    ∑ x, unif T x * (1+evenD A x i) = 1 := by
  have ht := sum_neg (fun x => unif T x * den (col A i) x)
  have he (x : Row T) : unif T x * (1+evenD A x i) =
      (unif T x * den (col A i) x + unif T (Sprint.neg x) * den (col A i) (Sprint.neg x))/2 := by
    unfold evenD centered unif
    ring
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib]
  rw [ht,den_mass]
  norm_num

lemma odd_moment (A : Mat T) (i j : Fin T) :
    ∑ x, unif T x * (oddD A x i * sign (x j)) = A j i := by
  have ht := sum_neg (fun x => unif T x * (den (col A i) x * sign (x j)))
  have he (x : Row T) : unif T x * (oddD A x i * sign (x j)) =
      (unif T x * (den (col A i) x * sign (x j)) +
        unif T (Sprint.neg x) * (den (col A i) (Sprint.neg x) * sign (Sprint.neg x j)))/2 := by
    rw [neg_s]
    unfold oddD centered unif
    ring
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib]
  rw [ht,den_moment]
  unfold col;ring

lemma dominated {A : Mat T} (ha : ∀ i j, |A i j| ≤ 1) (i : Fin T) (x : Row T) :
    |oddD A x i| ≤ 1+evenD A x i := by
  have hh (y : Row T) : 0 ≤ den (col A i) y := by
    apply Finset.prod_nonneg
    intro j _
    have ht : |col A i j * sign (y j)| ≤ 1 := by rw [abs_mul,absS,mul_one];exact ha j i
    linarith [(abs_le.mp ht).1]
  unfold oddD evenD centered
  exact abs_le.mpr ⟨by linarith [hh x],by linarith [hh (Sprint.neg x)]⟩

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def sqGram (A : Mat T) (i j : Fin T) := ip (col A i) (col A j)
def remGram (A : Mat T) (i j : Fin T) :=
  Ridge.inner (unif T) (fun x => centered A x i) (fun x => centered A x j) - sqGram A i j

def budgetD (L : ℝ) := L^2 + Real.exp (L^2) * (2 * L^4)

structure MatrixBound (A : Mat T) (L : ℝ) : Prop where
  coord : ∀ i j, |A i j| ≤ 1
  op : ∀ x, norm2 (act A x) ≤ L^2 * norm2 x

lemma dual_bound {A : Mat T} (ha : ∀ x, norm2 (act A x) ≤ L^2 * norm2 x)
    (v : Fin T → ℝ) :
    norm2 (fun j => ip v (col A j)) ≤ L^2 * norm2 v := by
  let w := fun j => ip v (col A j)
  have e : ip v (act A w) = norm2 w := by
    simp only [act,ip,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq]
    conv_rhs => lhs; unfold w ip col
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have cs : ip v (act A w)^2 ≤ norm2 v * norm2 (act A w) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (act A w)
  rw [e] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left (ha w) (nn_norm v))
  change norm2 w ≤ _
  rcases (nn_norm w).eq_or_lt with hz|hz
  · rw [← hz];exact mul_nonneg (sq_nonneg _) (nn_norm v)
  exact le_of_mul_le_mul_right (by linarith only [h]) hz

namespace MatrixBound
variable {A : Mat T} (ha : MatrixBound A L)
include ha

lemma col_bound (i : Fin T) : norm2 (col A i) ≤ L^2 := by
  have h := ha.op (Ridge.FilterMap.unit i)
  rw [norm_unit,mul_one,show act A (Ridge.FilterMap.unit i) = col A i from
    funext (fun j => action_unit A i j)] at h
  exact h

lemma row_bound (i : Fin T) : norm2 (A i) ≤ L^2 := by
  have h := dual_bound ha.op (Ridge.FilterMap.unit i)
  have e (j : Fin T) : ip (Ridge.FilterMap.unit i) (col A j) = A i j := by
    simp [ip,Ridge.FilterMap.unit,col,ite_mul]
  simpa only [e,norm_unit,mul_one] using h

lemma rem_bound (i : Fin T) :
    ∑ j, |remGram A i j| ≤ Real.exp (L^2) * (2*L^4) := by
  have he (j : Fin T) :
      remGram A i j = (∏ k, (1+col A i k*col A j k))-1-sqGram A i j := by
    have e (x : Row T) : unif T x * (centered A x i * centered A x j) =
        unif T x * (den (col A i) x * den (col A j) x) - unif T x * den (col A i) x -
        unif T x * den (col A j) x + unif T x := by unfold centered;ring
    simp only [remGram,Ridge.inner,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      den_pair,den_mass,unif_one]
    ring
  have hf (j : Fin T) : |remGram A i j| ≤ Real.exp (L^2) *
      ((sqGram A i j)^2 + ∑ k, (col A i k * col A j k)^2) := by
    rw [he]
    apply prod_error _ _ (sq_nonneg L)
    · have u := Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
        (show col A i k * col A j k ≤ ((col A i k)^2 + (col A j k)^2)/2 by
          nlinarith [sq_nonneg (col A i k-col A j k)]))
      rw [← Finset.sum_div,Finset.sum_add_distrib] at u
      exact u.trans (by change (norm2 (col A i)+norm2 (col A j))/2 ≤ L^2
                        linarith [ha.col_bound i,ha.col_bound j])
    · intro k
      rw [abs_mul]
      exact (mul_le_mul (ha.coord k i) (ha.coord k j) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hf j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h1 : ∑ j, (sqGram A i j)^2 ≤ L^4 :=
    (dual_bound ha.op (col A i)).trans
      ((mul_le_mul_of_nonneg_left (ha.col_bound i) (sq_nonneg L)).trans_eq (by ring))
  have h2 : ∑ j, ∑ k, (col A i k*col A j k)^2 ≤ L^4 := by
    rw [Finset.sum_comm]
    refine le_trans (b:=(norm2 (col A i))*L^2) ?_
      ((mul_le_mul_of_nonneg_right (ha.col_bound i) (sq_nonneg L)).trans_eq (by ring))
    rw [norm2,Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.row_bound k) (sq_nonneg _)
  linarith only [h1,h2]
end MatrixBound
end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

lemma image_expand (V : Scores T) (v : Fin T → ℝ) :
    Ridge.inner (unif T) (Ridge.image V v) (Ridge.image V v) =
      ∑ i, ∑ j, (v i * v j) * Ridge.inner (unif T) (fun y => V y i) (fun y => V y j) := by
  unfold Ridge.inner Ridge.image Ridge.dot
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma gram_expand (A : Mat T) (v : Fin T → ℝ) :
    norm2 (act A v) = ∑ i, ∑ j, (v i * v j) * sqGram A i j := by
  simp only [norm2,act,ip,sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [sqGram,ip,col,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma schur (M : Mat T) (hs : ∀ i j, M i j = M j i) (hb : ∀ i, ∑ j, |M i j| ≤ B)
    (v : Fin T → ℝ) : ∑ i, ∑ j, (v i * v j) * M i j ≤ B * norm2 v := by
  let e (i j : Fin T) := (v i)^2*|M i j|
  have h (i j : Fin T) : v i * v j * M i j ≤ (e i j+e j i)/2 := by
    unfold e
    rw [hs j i]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    nlinarith only [mul_nonneg (sq_nonneg (|v i|-|v j|)) (abs_nonneg (M i j)),
      congrArg (fun z => z*|M i j|) (sq_abs (v i)),
      congrArg (fun z => z*|M i j|) (sq_abs (v j))]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j).trans ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => e j i)]
  have he : ∑ i, ∑ j, e i j ≤ B * norm2 v := by
    rw [mul_comm,norm2,Finset.sum_mul]
    simp only [e,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
  linarith only [he]

namespace MatrixBound
variable {A : Mat T} (ha : MatrixBound A L)
include ha

lemma centered_bound (v : Fin T → ℝ) :
    Ridge.inner (unif T) (Ridge.image (centered A) v) (Ridge.image (centered A) v) ≤
      budgetD L * norm2 v := by
  have e (i j : Fin T) :
      Ridge.inner (unif T) (fun x => centered A x i) (fun x => centered A x j) =
      remGram A i j + sqGram A i j := by unfold remGram;ring
  have g (i j : Fin T) : remGram A i j = remGram A j i := by
    unfold remGram Ridge.inner sqGram ip
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [image_expand]
  simp only [e,mul_add,Finset.sum_add_distrib]
  rw [← gram_expand,budgetD,add_mul,add_comm (L^2*norm2 v)]
  exact add_le_add (schur _ g ha.rem_bound v) (ha.op v)

lemma sides_bound (v : Fin T → ℝ) {s : ℝ} (hs : s^2 = 1) :
    let V := fun x i => (centered A x i + s*centered A (Sprint.neg x) i)/2
    Ridge.inner (unif T) (Ridge.image V v) (Ridge.image V v) ≤ budgetD L * norm2 v := by
  intro V
  let f := Ridge.image (centered A) v
  have he (x : Row T) : Ridge.image V v x = (f x + s*f (Sprint.neg x))/2 := by
    simp only [f,V,Ridge.image,Ridge.dot,div_mul_eq_mul_div,add_mul,mul_assoc,
      ← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  let g (x : Row T) := unif T x * (f x*f x)
  have h (x : Row T) : unif T x * (Ridge.image V v x * Ridge.image V v x) ≤
      (g x+g (Sprint.neg x))/2 := by
    rw [he]
    have e : unif T (Sprint.neg x) = unif T x := rfl
    unfold g
    rw [e,← mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (unif_pos x)
    nlinarith only [sq_nonneg (f x-s*f (Sprint.neg x)),
      congrArg (fun z => z*f (Sprint.neg x)^2) hs]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun x _ => h x).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,sum_neg]
  exact le_trans (le_of_eq (by ring : ((∑ x,g x)+∑ x,g x)/2=∑ x,g x)) (ha.centered_bound v)

lemma odd_bound (v : Fin T → ℝ) :
    Ridge.inner (unif T) (Ridge.image (oddD A) v) (Ridge.image (oddD A) v) ≤
      budgetD L * norm2 v := by
  unfold oddD
  simpa only [neg_one_mul,← sub_eq_add_neg] using ha.sides_bound v (s:=-1) (by norm_num)

lemma even_bound (v : Fin T → ℝ) :
    Ridge.inner (unif T) (Ridge.image (evenD A) v) (Ridge.image (evenD A) v) ≤
      budgetD L * norm2 v := by
  unfold evenD
  simpa only [one_mul] using ha.sides_bound v (s:=1) (by norm_num)

end MatrixBound
end Balanced
end

