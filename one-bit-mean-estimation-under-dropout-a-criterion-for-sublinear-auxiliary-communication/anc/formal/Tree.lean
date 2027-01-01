import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

/-- Coordinate convention: p is the fraction sent to the left child.
    k denotes the *child* width. -/
theorem displacement (k p x y z : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hr : p ≤ 1)
    (hz : z = (1-2*p)/4 + (p*x+(1-p)*y)/2) :
    |p-1/2| *k ≤ 2*k*|z| + (p*(k*|x|)+(1-p)*(k*|y|)) := by
  have he : p-1/2 = p*x+(1-p)*y-2*z := by linarith
  rw [he]
  have hb := abs_sub (p*x+(1-p)*y) (2*z)
  have ht := abs_add_le (p*x) ((1-p)*y)
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hr)] at ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  nlinarith [mul_le_mul_of_nonneg_right hb hk,mul_le_mul_of_nonneg_right ht hk]

theorem branch_square (d l r a b c k p : ℝ)
    (hp : 0 ≤ p) (hr : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ k) (hq : 0 ≤ r) (hq' : r ≤ k)
    (hd : 0 ≤ d) (h1 : d ≤ a+p*l+(1-p)*r)
    (h2 : |p-1/2| *k ≤ a+(p*b+(1-p)*c)) :
    d^2 ≤ 3/4*(l^2+r^2)+18*a^2+9*(b^2+c^2) := by
  let u := (l+r)/2
  let v := p*b+(1-p)*c
  have h3 : (p-1/2)*(l-r) ≤ a+v := by
    unfold v
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (show |l-r| ≤ k from abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _)).trans h2
  have h4 : d ≤ u+(2*a+v) := by unfold u; linarith
  have h5 : v^2 ≤ b^2+c^2 := by
    unfold v
    have hh : 0 ≤ 1-p := sub_nonneg.mpr hr
    nlinarith [mul_nonneg (mul_nonneg hp hh) (sq_nonneg (b-c)),
      mul_nonneg hp (sq_nonneg c),mul_nonneg hh (sq_nonneg b)]
  have h6 : 2*u^2 ≤ l^2+r^2 := by unfold u; nlinarith [sq_nonneg (l-r)]
  have h7 : (2*a+v)^2 ≤ 6*a^2 + 3*v^2 := by nlinarith [sq_nonneg (a-v)]
  nlinarith [pow_le_pow_left₀ hd h4 2, sq_nonneg (u-2*(2*a+v))]

theorem potential_step (d l r a b c e L R B C : ℝ)
    (h : d^2 ≤ 3/4*(l^2+r^2)+18*a^2+9*(b^2+c^2))
    (he : e ≤ L+R+2*a*d)
    (hl : L + 3/10*l^2 + 18/5*b^2 ≤ 104/5*B)
    (hr : R + 3/10*r^2 + 18/5*c^2 ≤ 104/5*C) :
    e + 3/10*d^2 + 18/5*a^2 ≤ 104/5*(a^2+B+C) := by
  nlinarith [sq_nonneg (d-10*a)]

variable {ι : Type*}
def dotOn (I : Finset ι) (x y : ι → ℝ) := ∑ i ∈ I, x i*y i
def normOn (I : Finset ι) (x : ι → ℝ) := dotOn I x x

/-- Coordinates outside a node's cells are padded with zero. u sums
    the unsigned contributions from the entire subtree, including its root.
    A node is empty if its weight vector is zero. -/
inductive Aligned (I : Finset ι) : ℝ → ℝ → (ι → ℝ) → (ι → ℝ) → ℝ → Prop
  | leaf (k z : ℝ) (w : ι → ℝ) (hk : 0 ≤ k) (hz : |z| ≤ 1/2)
      (hw : ∀ i ∈ I, 0 ≤ w i) (hm : ∑ i ∈ I, w i ≤ 1) :
      Aligned I k z w (fun i => k*|z| * w i) ((k*|z|)^2)
  | fork (k p x y z B C : ℝ) (l r u v : ι → ℝ)
      (left : Aligned I k x l u B) (right : Aligned I k y r v C)
      (hp : 0 ≤ p) (hr : p ≤ 1) (hz : |z| ≤ 1/2)
      (hpos : z = (1-2*p)/4 + (p*x+(1-p)*y)/2)
      (hdis : ∀ i ∈ I, (l i=0 ∧ u i=0) ∨ (r i=0 ∧ v i=0)) :
      Aligned I (2*k) z (fun i => p*l i+(1-p)*r i)
        (fun i => u i + v i + 2*k*|z| * (p*l i+(1-p)*r i))
        ((2*k*|z|)^2+B+C)

def validMass (I : Finset ι) (w : ι → ℝ) :=
  (∀ i ∈ I, 0 ≤ w i) ∧ (∑ i ∈ I, w i) ≤ 1

theorem mass_square {I : Finset ι} {w : ι → ℝ} (h : validMass I w) :
    0 ≤ normOn I w ∧ normOn I w ≤ 1 := by
  constructor
  · exact sum_nonneg (fun i _ => mul_self_nonneg (w i))
  · refine le_trans ?_ h.2
    apply sum_le_sum
    intro i hi
    have ht : w i ≤ 1 := (single_le_sum h.1 hi).trans h.2
    exact mul_le_of_le_one_right (h.1 i hi) ht


theorem combine_mass {I : Finset ι} {l r : ι → ℝ} (p : ℝ)
    (hp : 0 ≤ p) (hr : p ≤ 1) (hl : validMass I l) (hq : validMass I r) :
    validMass I (fun i => p*l i+(1-p)*r i) := by
  constructor
  · intro i hi
    exact add_nonneg (mul_nonneg hp (hl.1 i hi)) (mul_nonneg (sub_nonneg.mpr hr) (hq.1 i hi))
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hl.2 hp,mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr hr)]

theorem combine_dot (I : Finset ι) (l r u v : ι → ℝ) (p a : ℝ)
    (hdis : ∀ i ∈ I, (l i=0 ∧ u i=0) ∨ (r i=0 ∧ v i=0)) :
    let w := fun i => p*l i+(1-p)*r i
    let f := fun i => u i+v i+a*w i
    dotOn I w f = a*normOn I w + p*dotOn I l u+(1-p)*dotOn I r v := by
  intro w f
  unfold normOn dotOn
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold f w
  rcases hdis i hi with h|h <;> rw [h.1,h.2] <;> ring

theorem combine_energy (I : Finset ι) (u v w : ι → ℝ) (a : ℝ)
    (hdis : ∀ i ∈ I, u i=0 ∨ v i=0) :
    let f := fun i => u i+v i+a*w i
    normOn I f ≤ normOn I u+normOn I v+2*a*dotOn I w f := by
  intro f
  unfold normOn dotOn
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  unfold f
  rcases hdis i hi with h|h <;> rw [h] <;> nlinarith [sq_nonneg (a*w i)]

theorem tree_certificate {I : Finset ι} {k z B : ℝ} {w u : ι → ℝ}
    (ht : Aligned I k z w u B) :
    0 ≤ k ∧ validMass I w ∧ 0 ≤ dotOn I w u ∧ dotOn I w u ≤ k ∧
    normOn I u + 3/10*(dotOn I w u)^2 + 18/5*(k*|z|)^2 ≤ 104/5*B := by
  induction ht with
  | leaf k z w hk hz hw hm =>
    have hv : validMass I w := ⟨hw,hm⟩
    obtain ⟨h0,h1⟩ := mass_square hv
    let a := k*|z|
    have ha : 0 ≤ a := by unfold a; positivity
    have h2 : a ≤ k := by unfold a; nlinarith [mul_le_mul_of_nonneg_left hz hk]
    have he : dotOn I w (fun i => a*w i) = a*normOn I w := by
      unfold normOn dotOn
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hj : normOn I (fun i => a*w i) = a^2*normOn I w := by
      unfold normOn dotOn
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h3 := mul_le_of_le_one_right ha h1
    have h4 := mul_nonneg ha h0
    refine ⟨hk,hv,?_,?_,?_⟩
    · exact h4.trans he.ge
    · exact he.le.trans (h3.trans h2)
    · change normOn I (fun i => a*w i) + 3/10*(dotOn I w (fun i => a*w i))^2 +
        18/5*a^2 ≤ 104/5*a^2
      rw [he,hj]
      nlinarith [pow_le_pow_left₀ h4 h3 2,mul_le_of_le_one_right (sq_nonneg a) h1]
  | fork k p x y z B C l r u v _ _ hp hr hz hpos hdis ihl ihr =>
    obtain ⟨hk,hl,hl0,hl1,hl2⟩ := ihl
    obtain ⟨_,hq,hq0,hq1,hq2⟩ := ihr
    let w := fun i => p*l i+(1-p)*r i
    let a := 2*k*|z|
    let f := fun i => u i+v i+a*w i
    have hw : validMass I w := combine_mass p hp hr hl hq
    obtain ⟨h0,h1⟩ := mass_square hw
    have he : dotOn I w f = a*normOn I w + p*dotOn I l u+(1-p)*dotOn I r v :=
      combine_dot I l r u v p a hdis
    have ha : 0 ≤ a := by unfold a; positivity
    have hpa := sub_nonneg.mpr hr
    have hd : 0 ≤ dotOn I w f := by rw [he]; positivity
    have hu : dotOn I w f ≤ a+p*dotOn I l u+(1-p)*dotOn I r v := by
      rw [he]; linarith [mul_le_of_le_one_right ha h1]
    have hb : dotOn I w f ≤ 2*k := by
      have hak : a ≤ k := by unfold a; nlinarith [mul_le_mul_of_nonneg_left hz hk]
      linarith [mul_le_mul_of_nonneg_left hl1 hp,mul_le_mul_of_nonneg_left hq1 hpa]
    refine ⟨by positivity,hw,hd,hb,?_⟩
    have hbs := branch_square _ _ _ a _ _ k p hp hr hl0 hl1 hq0 hq1 hd hu
      (displacement k p x y z hk hp hr hpos)
    have hsep (i) (hi : i ∈ I) : u i=0 ∨ v i=0 :=
      (hdis i hi).imp And.right And.right
    exact potential_step _ _ _ _ _ _ _ _ _ _ _ hbs (combine_energy I u v w a hsep) hl2 hq2

theorem tree_bound {I : Finset ι} {k z B : ℝ} {w u : ι → ℝ}
    (ht : Aligned I k z w u B) : (∑ i ∈ I, (u i)^2) ≤ 104/5*B := by
  have h := (tree_certificate ht).2.2.2.2
  simp only [sq]
  change normOn I u ≤ _
  nlinarith [sq_nonneg (dotOn I w u),sq_nonneg (k*|z|)]


/-- For each physical cell the sum F of all (possibly dependent)
    contributions has |F| ≤ 4 U, and conditional E|F| ≤ 2 U. -/
theorem tree_second {I : Finset ι} {k z B : ℝ} {w u : ι → ℝ}
    (ht : Aligned I k z w u B) {Ω : Type*} (A : Finset Ω)
    (p F : ι → Ω → ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i)
    (hp : ∀ i ∈ I, ∀ x ∈ A, 0 ≤ p i x)
    (hm : ∀ i ∈ I, ∀ x ∈ A, |F i x| ≤ 4*u i)
    (ha : ∀ i ∈ I, ∑ x ∈ A, p i x*|F i x| ≤ 2*u i) :
    (∑ i ∈ I, ∑ x ∈ A, p i x*(F i x)^2) ≤ 8*(104/5)*B := by
  rw [mul_assoc 8]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tree_bound ht) (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ x ∈ A, 4*u i*(p i x*|F i x|) := by
      apply sum_le_sum
      intro x hx
      rw [← sq_abs]
      have hh := mul_le_mul_of_nonneg_right (hm i hi x hx) (abs_nonneg (F i x))
      nlinarith [mul_le_mul_of_nonneg_left hh (hp i hi x hx)]
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (ha i hi) (hu i hi)]

theorem tree_rough {I : Finset ι} {k z B : ℝ} {w u : ι → ℝ}
    (ht : Aligned I k z w u B) (F : ι → ℝ)
    (hm : ∀ i ∈ I, |F i| ≤ 32*u i) :
    (∑ i ∈ I, (F i)^2) ≤ 1024*(104/5)*B := by
  rw [mul_assoc 1024]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tree_bound ht) (by norm_num : (0:ℝ) ≤ 1024))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h := pow_le_pow_left₀ (abs_nonneg (F i)) (hm i hi) 2
  rw [sq_abs] at h
  nlinarith

end Dropout

#print axioms Dropout.displacement
#print axioms Dropout.branch_square
#print axioms Dropout.potential_step
#print axioms Dropout.mass_square
#print axioms Dropout.combine_mass
#print axioms Dropout.combine_dot
#print axioms Dropout.combine_energy
#print axioms Dropout.tree_certificate
#print axioms Dropout.tree_bound
#print axioms Dropout.tree_second
#print axioms Dropout.tree_rough
