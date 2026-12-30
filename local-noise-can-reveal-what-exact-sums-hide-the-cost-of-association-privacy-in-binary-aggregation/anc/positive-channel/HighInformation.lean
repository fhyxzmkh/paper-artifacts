import LocalPath
import Profiles

/-!
# High-information risk with face mixtures and a spectral tail

The main statements are High.high_lower and High.high_upper at the end.
High.construct isolates the part that only uses the normalized gain estimate.
The independent audit is AuditHigh.lean.
-/

/-! ## 1. Posterior scores of the actual channel -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

abbrev P (Q : Channel T) := uniformAverage Q
lemma total (Q : Channel T) : ∑ y, P Q y = 1 := by
  unfold P uniformAverage
  rw [← Finset.sum_div,Finset.sum_comm]
  simp [Channel.mass]

lemma pure_max (hp : PureLDP Q ε) (x y : Row T) :
    Q.weight x y ≤ Real.exp ε * P Q y := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun z _ => hp x z y
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  unfold P uniformAverage
  rw [← mul_div_assoc,le_div_iff₀ (cardPos T),mul_comm]
  exact h

def post (Q : Channel T) (v : Fin T → ℝ) (y : Row T) :=
  (∑ x, Q.weight x y * ip v (Positive.signs x)) / (cubeSize T * P Q y)

lemma post_eq (Q : Channel T) (v : Fin T → ℝ) (y : Row T) :
    P Q y * post Q v y = (∑ x, Q.weight x y * ip v (Positive.signs x)) / cubeSize T := by
  have hc : 0 < cubeSize T := cardPos T
  by_cases hy : P Q y = 0
  · have ht : ∑ x, Q.weight x y = 0 := by
      exact (div_eq_zero_iff.mp hy).resolve_right hc.ne'
    have hz (x : Row T) : Q.weight x y = 0 := le_antisymm
      ((Finset.single_le_sum (f:=fun z => Q.weight z y) (fun z _ => Q.nonneg z y)
        (Finset.mem_univ x)).trans_eq ht) (Q.nonneg x y)
    simp [hy,hz]
  unfold post
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ hy]

lemma post_le (hp : PureLDP Q ε) (v : Fin T → ℝ) (y : Row T) :
    post Q v y ^2 ≤ Real.exp ε * norm2 v := by
  have hc : 0 < cubeSize T := cardPos T
  have hP := uniformAverage_nonneg Q y
  change 0 ≤ P Q y at hP
  have hv : 0 ≤ norm2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hP.eq_or_lt with hz|hz
  · rw [post,← hz,mul_zero,div_zero]; simpa using mul_nonneg (Real.exp_pos ε).le hv
  have he : ∑ x, Q.weight x y = cubeSize T * P Q y := by
    unfold P uniformAverage cubeSize
    exact (mul_div_cancel₀ _ hc.ne').symm
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=fun x => Q.weight x y) (g:=fun x => Q.weight x y * ip v (Positive.signs x)^2)
    (r:=fun x => Q.weight x y * ip v (Positive.signs x))
    (fun x _ => Q.nonneg x y) (fun x _ => mul_nonneg (Q.nonneg x y) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))
  rw [he] at cs
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_right (pure_max hp x y) (sq_nonneg (ip v (Positive.signs x)))
  rw [← Finset.mul_sum,linear_norm] at hu
  rw [post,div_pow,div_le_iff₀ (by positivity)]
  exact (cs.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq (by ring)

abbrev Mat (T : ℕ) := Fin T → Fin T → ℝ
abbrev Scores (T : ℕ) := Row T → Fin T → ℝ
def pushed (Q : Channel T) (A : Mat T) (y : Row T) (i : Fin T) :=
  post Q (fun j => A j i) y

lemma image_pushed (Q : Channel T) (A : Mat T) (x : Fin T → ℝ) (y : Row T) :
    Ridge.image (pushed Q A) x y = post Q (act A x) y := by
  simp only [Ridge.image,Ridge.dot,pushed,post,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [ip,act,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma budget_true (hp : PureLDP Q ε) (A : Mat T) {L : ℝ}
    (hl : 0 ≤ L) (ha : ∀ x, norm2 (act A x) ≤ L*norm2 x) (y : Row T) :
    norm2 (pushed Q A y) ≤ Real.exp ε * L := by
  let x := pushed Q A y
  have g := (post_le hp (act A x) y).trans
    (mul_le_mul_of_nonneg_left (ha x) (Real.exp_pos ε).le)
  rw [← image_pushed,show Ridge.image (pushed Q A) x y = norm2 x by
    simp only [Ridge.image,Ridge.dot,norm2,sq,x]] at g
  have h0 : 0 ≤ norm2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with h|h
  · change norm2 x ≤ _
    rw [← h];positivity
  change norm2 x ≤ _
  exact le_of_mul_le_mul_right (by linarith only [g]) h

lemma post_moment (hc : Calibrated Q μ) (v : Fin T → ℝ) (j : Fin T) :
    Ridge.inner (P Q) (fun y => sign (y j)) (post Q v) = μ j * v j := by
  have e (y : Row T) : P Q y * (sign (y j)*post Q v y) =
      (∑ x, (ip v (Positive.signs x)) * (Q.weight x y * sign (y j))) / cubeSize T := by
    rw [mul_left_comm,post_eq,← mul_div_assoc,Finset.mul_sum]
    exact congrArg (fun r => r / cubeSize T) (Finset.sum_congr rfl fun _ _ => by ring)
  unfold Ridge.inner
  simp only [e,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,(hc j).2]
  have he (x : Row T) : ip v (Positive.signs x) * (μ j * sign (x j)) =
      μ j * (ip v (Positive.signs x)* sign (x j)) := by ring
  simp only [he,← Finset.mul_sum,linear_moment]
  have ht : 0 < cubeSize T := cardPos T
  field_simp

#print axioms budget_true
#print axioms post_moment
end High
end

/-! ## 2. Linear input paths and comparison rows -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

lemma avg (Q : Channel T) (y : Row T) :
    ∑ x, 1/cubeSize T * Q.weight x y = P Q y := by
  rw [← Finset.mul_sum,one_div,inv_mul_eq_div]
  rfl

lemma signed_law (Q : Channel T) (v : Fin T → ℝ) (s : ℝ) (y : Row T) :
    ∑ x, tiltInput s v x / adjust s v * Q.weight x y =
      s/adjust s v * (P Q y * post Q v y) := by
  rw [post_eq,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by unfold tiltInput;ring

lemma build_tilt (p : MaskLaw T) (w : Row T → ℝ) {s c u : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s)
    (hu : u ≤ 1/2) (hu0 : 0 ≤ u) (h0 : ∑ y, P Q y * w y = 0)
    (hb : ∀ y, P Q y / c ≤ p.weight y)
    (hw : ∀ y, s*|w y| ≤ u) :
    ∃ g : LinearRow T, g.base = p ∧ (∀ y, g.z y = s/c * (P Q y*w y)) ∧
      g.energy ≤ (1+2*u)*s^2*Ridge.inner (P Q) w w := by
  have hcp : 0 < c := by linarith
  let a (y : Row T) := s/c * (P Q y*w y)
  let v (y : Row T) := a y / p.weight y
  have hl (y : Row T) : |a y| ≤ p.weight y * (s*|w y|) := by
    have hy : 0 ≤ P Q y := uniformAverage_nonneg Q y
    unfold a
    rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg hs hcp.le),abs_of_nonneg hy]
    exact (le_of_eq (by ring : s/c * (P Q y * |w y|) = P Q y / c * (s*|w y|))).trans
      (mul_le_mul_of_nonneg_right (hb y) (by positivity))
  have hv (y : Row T) : |v y| ≤ s*|w y| := by
    rcases (p.nonneg y).eq_or_lt with h|h
    · rw [show v y = 0 by simp [v,← h],abs_zero];positivity
    unfold v
    rw [abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm]
    exact hl y
  have hz (y : Row T) : p.weight y * v y = a y := by
    rcases (p.nonneg y).eq_or_lt with h|h
    · have h' := hl y
      rw [← h,zero_mul] at h'
      rw [← h,zero_mul,abs_nonpos_iff.mp h']
    exact mul_div_cancel₀ _ h.ne'
  have hz' : ∑ y, p.weight y * v y = 0 := by
    simp only [hz,a,← Finset.mul_sum,h0,mul_zero]
  let g : LinearRow T := ⟨p,v,hz',fun y => (hv y).trans ((hw y).trans hu)⟩
  refine ⟨g,rfl,hz,?_⟩
  have point (y : Row T) :
      p.weight y * |v y|^2 + 2*(p.weight y * |v y|^3) ≤
      (1+2*u)*s^2*(P Q y*(w y*w y)) := by
    have hy := p.nonneg y
    have hy' : 0 ≤ P Q y := uniformAverage_nonneg Q y
    have hm : p.weight y * |v y| = s/c * (P Q y*|w y|) := by
      have e := congrArg abs (hz y)
      simpa only [a,abs_mul,abs_of_nonneg hy,abs_of_nonneg hy',abs_of_nonneg
        (div_nonneg hs hcp.le)] using e
    have h1 := mul_le_mul_of_nonneg_right ((hv y).trans (hw y))
      (by positivity : 0 ≤ p.weight y * |v y|^2)
    have h2 : p.weight y * |v y|^2 ≤ s^2 * (P Q y*(w y*w y)) := by
      rw [sq,← mul_assoc,hm]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self hs hc)
        (show 0 ≤ P Q y*|w y| by positivity)) (hv y) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [← sq (w y),← sq_abs (w y)]
      ring
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+2*u)]
  unfold LinearRow.energy LinearRow.moment Ridge.inner
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => point y

theorem make_model (Q : Channel T) (v : Fin T → ℝ) (w : Row T → ℝ) (i : Fin T)
    {s u : ℝ} (hi : 0 < v i) (hs : 0 < s) (hu : u ≤ 1/2) (hu0 : 0 ≤ u)
    (h0 : ∑ y, P Q y * w y = 0) (hw : ∀ y, s*|w y| ≤ u) :
    ∃ D : Model Q (s*v i/adjust s v),
      D.g.energy ≤ (1+2*u)*s^2*Ridge.inner (P Q) w w ∧
      ∀ I, walshGap (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) I =
        -(s/adjust s v) * Ridge.inner (P Q) (walshChar I) (fun y => post Q v y - w y) := by
  obtain ⟨f,hf,hu'⟩ := signed_path v s i
  have hc := (adjust_bound s v).1
  have hc' : 0 < adjust s v := by linarith
  let p := f.report Q 0 (by norm_num)
  have hbase (y : Row T) : p.weight y = ∑ x, f.a x * Q.weight x y := by
    simp only [p,report_eq,zero_mul,add_zero]
  have hb (y : Row T) : P Q y / adjust s v ≤ p.weight y := by
    rw [← avg,hbase,Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hf,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) hc'.le) (Q.nonneg x y)
  obtain ⟨g,he,hz,hE⟩ := build_tilt p w hc hs.le hu hu0 h0 hb hw
  let D : Model Q (s*v i/adjust s v) := ⟨i,f,g,fun y => by rw [he,hbase],by positivity⟩
  refine ⟨D,hE,fun I => ?_⟩
  change walshGap (g.tilt 1 _) (f.report Q 1 _) I = _
  simp only [walshGap_eq_moment_sub,MaskLaw.moment,← Finset.sum_sub_distrib,Ridge.inner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearRow.tilt,law,he,hbase,hz,report_eq,hu',signed_law]
  ring

#print axioms make_model
end High
end

/-! ## 3. The discrepancy and its energy budget -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

def err (Q : Channel T) (A : Mat T) (W : Scores T) (y : Row T) (i : Fin T) :=
  pushed Q A y i - W y i

lemma err_image (Q : Channel T) (A : Mat T) (W : Scores T) (x : Fin T → ℝ) :
    Ridge.image (err Q A W) x = fun y => post Q (act A x) y - Ridge.image W x y := by
  funext y
  rw [← image_pushed]
  simp only [Ridge.image,err,Ridge.dot,sub_mul,Finset.sum_sub_distrib]

lemma nn_norm (x : Fin T → ℝ) : 0 ≤ norm2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma inner_image (Q : Channel T) (f : Row T → ℝ) (W : Scores T) (x : Fin T → ℝ) :
    Ridge.inner (P Q) f (Ridge.image W x) =
      ∑ i, Ridge.inner (P Q) f (fun y => W y i) * x i := by
  simp only [Ridge.inner,Ridge.image,Ridge.dot,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

structure Design (Q : Channel T) (A : Mat T) (W : Scores T) (M : Mat T)
    (L F G h : ℝ) : Prop where
  op : ∀ x, norm2 (act A x) ≤ L^2 * norm2 x
  sup : ∀ y, norm2 (W y) ≤ F^2
  cen : ∀ i, ∑ y, P Q y * W y i = 0
  var : ∀ i, (T:ℝ)*Ridge.inner (P Q) (fun y => W y i) (fun y => W y i) ≤ h^2
  quad : ∀ x, (T:ℝ)*Ridge.inner (P Q) (Ridge.image W x) (Ridge.image W x) ≤ G^2 * norm2 x
  first : ∀ j i, Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => err Q A W y i) = M j i

namespace Design
variable {A M : Mat T} {W : Scores T} {L F G : ℝ}
variable (d : Design Q A W M L F G h)
include d

theorem budget (hp : PureLDP Q ε) :
    ∑ i, Ridge.inner (P Q) (fun y => err Q A W y i) (fun y => err Q A W y i) ≤
      2*(Real.exp ε*L^2 + F^2) := by
  unfold Ridge.inner
  rw [Finset.sum_comm]
  have ht : ∀ y, norm2 (err Q A W y) ≤ 2*(Real.exp ε*L^2 + F^2) := by
    intro y
    refine le_trans (b:=2*(norm2 (pushed Q A y)+norm2 (W y))) ?_
      (mul_le_mul_of_nonneg_left
        (add_le_add (budget_true hp A (sq_nonneg L) d.op y) (d.sup y)) (by norm_num))
    unfold norm2
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold err
    nlinarith only [sq_nonneg (pushed Q A y i + W y i)]
  simp only [← Finset.mul_sum,← sq]
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_left (ht y) (uniformAverage_nonneg Q y))).trans_eq ?_
  rw [← Finset.sum_mul]
  change (∑ y, P Q y) * _ = _
  rw [total,one_mul]

lemma center (x : Fin T → ℝ) : ∑ y, P Q y * Ridge.image W x y = 0 := by
  have e := inner_image Q (fun _ => 1) W x
  simpa only [Ridge.inner,one_mul,d.cen,zero_mul,Finset.sum_const_zero] using e

lemma moment (x : Fin T → ℝ) (j : Fin T) :
    Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (Ridge.image (err Q A W) x) = Ridge.dot (M j) x := by
  rw [inner_image,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,d.first]

end Design

def proxy (Q : Channel T) (K h : ℝ) (y : Row T) (i : Fin T) :=
  h / Real.sqrt T * (ip (H Q K i) (Positive.signs y) / Real.sqrt (Spectral.d Q K i))

lemma sign_center (hc : Calibrated Q μ) (j : Fin T) : ∑ y, P Q y * sign (y j) = 0 := by
  have hg : ∑ x : Row T, sign (x j) = 0 :=
    rev_zero (fun x => sign (x j)) (fun x => neg_s x j)
  unfold P uniformAverage
  simp only [div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [(hc j).2,← Finset.mul_sum,hg,mul_zero,zero_div]

lemma proxy_center (hc : Calibrated Q μ) (i : Fin T) :
    ∑ y, P Q y * proxy Q K h y i = 0 := by
  have e : ∑ y, P Q y * ip (H Q K i) (Positive.signs y) = 0 := by
    simp only [ip,Positive.signs,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [mul_left_comm (P Q _) (H Q K i j)]
    rw [← Finset.mul_sum,sign_center hc,mul_zero]
  simp only [proxy,← mul_assoc,← mul_div_assoc]
  have g (y : Row T) : P Q y * h / Real.sqrt T * ip (H Q K i) (Positive.signs y) =
      h / Real.sqrt T * (P Q y * ip (H Q K i) (Positive.signs y)) := by ring
  simp only [g,← Finset.sum_div,← Finset.mul_sum,e,mul_zero,zero_div]

lemma cov_score (Q : Channel T) (v : Fin T → ℝ) (j : Fin T) :
    Ridge.inner (P Q) (fun y => sign (y j)) (fun y => ip v (Positive.signs y)) = ip (cov Q j) v := by
  simp only [Ridge.inner,ip,Positive.signs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cov,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by unfold P;ring

lemma first_score (hc : Calibrated Q μ) (j i : Fin T) :
    Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => err Q (means Q K μ h) (proxy Q K h) y i) = mismatch Q K μ h j i := by
  let a := means Q K μ h
  have ht : 0 < (T:ℝ) := by exact_mod_cast (Fin.pos i)
  have he : Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => proxy Q K h y i) =
      h / Real.sqrt T * (low Q K j i / Real.sqrt (Spectral.d Q K i)) := by
    rw [← cov_proj,← cov_score]
    simp only [Ridge.inner,proxy,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e : Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => err Q a (proxy Q K h) y i) =
      Ridge.inner (P Q) (fun y => sign (y j)) (post Q (fun j => a j i)) -
      Ridge.inner (P Q) (fun y => sign (y j)) (fun y => proxy Q K h y i) := by
    simp only [Ridge.inner,err,pushed,mul_sub,Finset.sum_sub_distrib]
  change Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => err Q a (proxy Q K h) y i) = _
  rw [e,post_moment hc,he,mismatch,mul_sub,← mul_assoc,← mul_assoc, mul_div_cancel₀ _
    (Real.sqrt_pos.mpr ht).ne']
  unfold a
  ring

#print axioms first_score
end High
end

/-! ## 4. Projected comparisons under the face assumption -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

lemma cov_pair (Q : Channel T) (K : ℝ) (i j : Fin T) :
    Ridge.inner (P Q) (fun y => ip (H Q K i) (Positive.signs y))
      (fun y => ip (H Q K j) (Positive.signs y)) = low Q K i j := by
  have e (y : Row T) : P Q y * (ip (H Q K i) (Positive.signs y) * ip (H Q K j) (Positive.signs y)) =
      ∑ a, H Q K i a * (P Q y * (sign (y a) * ip (H Q K j) (Positive.signs y))) := by
    rw [show ip (H Q K i) (Positive.signs y) = ∑ a, H Q K i a * sign (y a) from rfl,
      Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold Ridge.inner
  simp only [e]
  rw [Finset.sum_comm]
  rw [low_symm Q K i j]
  refine Eq.trans ?_ (low_proj Q K j i)
  conv_rhs => unfold ip
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  have he := (cov_score Q (H Q K j) a).trans (cov_proj Q K a j)
  rw [show (∑ y, P Q y*(sign (y a)*ip (H Q K j) (Positive.signs y))) = _ from he,
    low_symm Q K a j]
  rw [mul_comm]

lemma proxy_pair (Q : Channel T) (K h : ℝ) (i j : Fin T) :
    (T:ℝ) * Ridge.inner (P Q) (fun y => proxy Q K h y i) (fun y => proxy Q K h y j) =
      h^2 * corr Q K i j := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (Fin.pos i)
  rw [corr,← cov_pair]
  simp only [Ridge.inner,proxy,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  generalize ip (H Q K i) (Positive.signs y) = a
  generalize ip (H Q K j) (Positive.signs y) = b
  have ht' : 0 < Real.sqrt T := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((T:ℝ)*(Real.sqrt T)⁻¹^2) * (h^2*(P Q y*(a*b)*
      ((Real.sqrt (Spectral.d Q K j))⁻¹ * (Real.sqrt (Spectral.d Q K i))⁻¹))) := by ring
    _ = _ := by rw [inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne',one_mul]

lemma proxy_sup (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (ht : 0 < T) (y : Row T) :
    norm2 (proxy Q K h y) ≤ h^2*(2/γ) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have e : norm2 (Positive.signs y) = (T:ℝ) := by
    have u (i : Fin T) : (Positive.signs y i)^2 = 1 := by unfold Positive.signs;cases y i <;> norm_num [sign]
    simp [norm2,u]
  let z := act (H Q K) (Positive.signs y)
  have g := (rescale hf hg hk z).trans ((H_contraction Q K _).trans_eq e)
  have he : norm2 (proxy Q K h y) =
      (h/Real.sqrt T)^2 * norm2 (fun i => z i / Real.sqrt (Spectral.d Q K i)) := by
    simp only [norm2,proxy,mul_pow,Finset.mul_sum,z,act]
  rw [he,div_pow,Real.sq_sqrt ht'.le]
  have gh := (le_div_iff₀' (by positivity : 0 < γ/2)).mpr g
  exact (mul_le_mul_of_nonneg_left gh (by positivity : 0 ≤ h^2/(T:ℝ))).trans_eq (by field_simp)

lemma proxy_quad (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (h : ℝ)
    (x : Fin T → ℝ) :
    (T:ℝ)*Ridge.inner (P Q) (Ridge.image (proxy Q K h) x) (Ridge.image (proxy Q K h) x) ≤
      h^2 * (2*K/γ)*norm2 x := by
  let z := fun i => x i / Real.sqrt (Spectral.d Q K i)
  have hk' : 0 < K := by linarith
  have h0 := (le_div_iff₀' (by positivity : 0 < γ/2)).mpr (rescale hf hg hk x)
  have h1 : ip z (act (low Q K) z) ≤ K*norm2 z := by
    have h2 : ip z (act (low Q K) z)^2 ≤ norm2 z * norm2 (act (low Q K) z) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    apply le_of_sq_le_sq _ (mul_nonneg hk'.le (nn_norm z))
    exact (h2.trans (mul_le_mul_of_nonneg_left (low_norm hf hg hk' z) (nn_norm z))).trans_eq (by ring)
  have h2 : ip z (act (low Q K) z) ≤ (2*K/γ)*norm2 x :=
    h1.trans ((mul_le_mul_of_nonneg_left h0 hk'.le).trans_eq (by field_simp))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h2 (sq_nonneg h)).trans_eq (mul_assoc _ _ _).symm)
  let W := proxy Q K h
  have swap (i : Fin T) :
      Ridge.inner (P Q) (Ridge.image W x) (fun y => W y i) =
      Ridge.inner (P Q) (fun y => W y i) (Ridge.image W x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  change (T:ℝ)*Ridge.inner (P Q) (Ridge.image W x) (Ridge.image W x) ≤ _
  rw [inner_image]
  simp only [swap,inner_image,Finset.sum_mul,Finset.mul_sum]
  unfold ip act
  simp only [ip,Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,← mul_assoc]
  unfold W
  rw [proxy_pair]
  unfold corr z
  ring

theorem positive_design (hc : Calibrated Q μ) (hf : Faces Q γ)
    (hg : 0 < γ) (hk : 2 ≤ K) (hh : 0 < h) (ht : 0 < T) :
    Design Q (means Q K μ h) (proxy Q K h) (mismatch Q K μ h)
      (2*K/γ) (Real.sqrt (h^2*(2/γ))) (Real.sqrt (h^2*(2*K/γ))) h := by
  have hk' : 0 < K := by linarith
  refine ⟨mean_op hf hg hk hh μ,?_,proxy_center hc,?_,?_,first_score hc⟩
  · intro y
    rw [Real.sq_sqrt (by positivity)]
    exact proxy_sup hf hg hk ht y
  · intro i
    rw [proxy_pair,corr,Real.mul_self_sqrt (pos_d hf hg hk i).le,
      show low Q K i i = Spectral.d Q K i from rfl,div_self (pos_d hf hg hk i).ne',mul_one]
  · intro x
    rw [Real.sq_sqrt (by positivity)]
    exact proxy_quad hf hg hk h x

#print axioms positive_design
end High
end

/-! ## 5. From Fourier levels to the endpoint cost -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
def omegaN (n : ℕ) (β : ℝ) := (1+((n-1:ℕ):ℝ)*β/2)⁻¹
def remainder (n T : ℕ) (β : ℝ) :=
  (n:ℝ)*(T:ℝ)*Real.exp (-(((n-1:ℕ):ℝ)*β)/12)

lemma split_levels (F : Finset (Fin T) → ℝ) (ω : ℝ) :
    (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅, F I ^ 2 * ω^I.card) =
      ω * (∑ j : Fin T, F {j} ^ 2) + ∑ I, Ridge.mass ω I * F I^2 := by
  let G (I : Finset (Fin T)) := if I = ∅ then 0 else F I^2 * ω^I.card
  have he (I : Finset (Fin T)) : G I =
      (∑ j : Fin T, if I = {j} then ω * F {j} ^2 else 0) + Ridge.mass ω I * F I^2 := by
    by_cases hz : I = ∅
    · subst I
      simp [G,Ridge.mass,fun j : Fin T => (Finset.singleton_nonempty j).ne_empty.symm]
    by_cases h1 : I.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h1
      simp [G,Ridge.mass,mul_comm]
    have h2 : 2 ≤ I.card := by have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hz);omega
    have hh (j : Fin T) : I ≠ {j} := fun e => h1 (e ▸ Finset.card_singleton j)
    simp [G,Ridge.mass,h2,hz,hh,mul_comm]
  have e : (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅, F I ^ 2 * ω^I.card) =
      ∑ I, G I := by
    conv_rhs => rw [← Finset.add_sum_erase _ G (Finset.mem_univ ∅),show G ∅ = 0 by simp [G],zero_add]
    exact Finset.sum_congr rfl fun I hi => by unfold G; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [e]
  simp only [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

variable {A M : Mat T} {W : Scores T} {L F G τ : ℝ}
    (D : Design Q A W M L F G h)
    (J : Ridge.FilterMap (P Q) (err Q A W) τ)

def coeff (Q : Channel T) (v : Row T → ℝ) (I : Finset (Fin T)) :=
  Ridge.inner (P Q) (walshChar I) v

include D in
lemma level_one (i : Fin T) :
    (T:ℝ) * ∑ j : Fin T, (coeff Q (Ridge.image (err Q A W) (J.C (unit i))) {j})^2 =
       J.drift M i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← D.moment,mul_pow,Real.sq_sqrt (Nat.cast_nonneg T)]
  simp [coeff,show walshChar {j} = (fun y : Row T => sign (y j)) from
    funext (fun _ => walshChar_singleton _ _)]

include D in
lemma level_bound {ω R : ℝ} (ho : 0 ≤ ω) (hr : (n:ℝ)*ω ≤ R) (hR : 1 ≤ R) (i : Fin T) :
    ((n:ℝ)*T) * (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
      (coeff Q (Ridge.image (err Q A W) (J.C (unit i))) I)^2 * ω^I.card) ≤
    R * J.loss n ω M i := by
  rw [split_levels]
  let z := ∑ j : Fin T, (coeff Q (Ridge.image (err Q A W) (J.C (unit i))) {j})^2
  change _ * (ω * z + J.higher ω i) ≤ _
  have hv : 0 ≤ J.higher ω i := Finset.sum_nonneg fun I _ =>
    mul_nonneg (by unfold Ridge.mass;split <;> positivity) (sq_nonneg _)
  have he : (T:ℝ)*z = J.drift M i := level_one D J i
  have hz : 0 ≤ z := by unfold z;positivity
  have hm : 0 ≤ J.movement i := Ridge.dot_pos _
  unfold Ridge.FilterMap.loss
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (T:ℝ)*z by positivity),
    mul_nonneg (zero_le_one.trans hR) hm,
    mul_le_mul_of_nonneg_right hR (show 0 ≤ (n:ℝ)*T*J.higher ω i by positivity)]

lemma delta_le {r β a Z : ℝ} (D : Model Q r) (hb : 0 ≤ β) (f : Finset (Fin T) → ℝ)
    (hgap : ∀ I, walshGap (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) I = -a*f I)
    (h : (n:ℝ)^2*a^2 * (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
      (f I)^2 * (omegaN n β)^I.card) ≤ Z) :
    D.delta n β ≤ Real.sqrt Z / 2 + remainder n T β := by
  unfold Model.delta Positive.cost remainder
  rw [mul_add,← mul_div_assoc]
  conv_lhs => rhs;rw [← mul_assoc]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt]
  · simp only [hgap,mul_pow,neg_sq,mul_assoc,← Finset.mul_sum]
    simpa only [omegaN,mul_assoc] using h
  · apply Finset.sum_nonneg
    intro I _
    positivity

#print axioms level_bound
#print axioms delta_le
end High
end

/-! ## 6. Signal and variance after regularization -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
variable {A M : Mat T} {W : Scores T} {L F G τ : ℝ}
    (D : Design Q A W M L F G h)
    (J : Ridge.FilterMap (P Q) (err Q A W) τ)

lemma action_unit (A : Mat T) (i j : Fin T) : act A (unit i) j = A j i := by
  simp [act,ip,unit,mul_ite]

lemma norm_unit (i : Fin T) : norm2 (unit i) = 1 := by simp [norm2,unit,ite_pow]
lemma norm_filter (i : Fin T) : norm2 (J.C (unit i)) ≤ 1 := by
  simpa only [norm2,sq,Ridge.dot] using
    ((J.basic (unit i)).1.trans_eq (show Ridge.dot (unit i) (unit i) = 1 by simp [Ridge.dot,unit]))

lemma move_eq (i : Fin T) :
    norm2 (unit i-J.C (unit i)) = J.movement i := by simp only [movement,norm2,sq,Ridge.dot]

lemma move_le (i : Fin T) {ω : ℝ} (ho : 0 ≤ ω) :
    norm2 (unit i-J.C (unit i)) ≤ J.loss n ω M i := by
  rw [move_eq,Ridge.FilterMap.loss]
  have hv : 0 ≤ J.higher ω i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold Ridge.mass;split <;> positivity) (sq_nonneg _)
  have hd : 0 ≤ J.drift M i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)*T*J.higher ω i)).trans
    (le_add_of_nonneg_right hd)

include D in
lemma steady (i : Fin T) {u : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ L)
    (hm : norm2 (unit i-J.C (unit i)) ≤ u^2) :
    A i i - L*u ≤ act A (J.C (unit i)) i := by
  have g := (D.op _).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg L))
  have h := (Finset.single_le_sum (f:=fun j => act A (unit i-J.C (unit i)) j ^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans g
  have e : act A (unit i-J.C (unit i)) i = A i i-act A (J.C (unit i)) i := by
    simp [act,ip,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,unit,mul_ite]
  rw [e,← mul_pow] at h
  linarith only [le_of_sq_le_sq h (by positivity)]

lemma Jimage (W : Scores T) (i : Fin T) (y : Row T) :
    Ridge.image W (J.C (unit i)) y =
      W y i - Ridge.image W (unit i - J.C (unit i)) y := by
  simp [Ridge.image,Ridge.dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,unit,mul_ite]

include D in
lemma variance (i : Fin T) {u : ℝ} (hu : 0 < u)
    (hm : norm2 (unit i-J.C (unit i)) ≤ u^2) :
    let w := Ridge.image W (J.C (unit i))
    (T:ℝ) * Ridge.inner (P Q) w w ≤ (1+u)*h^2 + (u+u^2)*G^2 := by
  let v := Ridge.image W (unit i-J.C (unit i))
  intro w
  have h1 : Ridge.inner (P Q) w w ≤
      (1+u)*Ridge.inner (P Q) (fun y => W y i) (fun y => W y i) +
      (1+1/u)*Ridge.inner (P Q) v v := by
    unfold Ridge.inner
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have he : w y = W y i - v y := Jimage J W i y
    rw [he]
    apply le_of_mul_le_mul_left _ hu
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ P Q y from uniformAverage_nonneg Q y)
      (sq_nonneg (u*W y i + v y))]
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T : 0 ≤ (T:ℝ))).trans ?_
  rw [mul_add,mul_left_comm (T:ℝ) (1+u),mul_left_comm (T:ℝ) (1+1/u)]
  refine add_le_add (mul_le_mul_of_nonneg_left (D.var i) (by positivity)) ?_
  have h2 := (D.quad _).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg G))
  exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+1/u)).trans_eq (by field_simp;ring)

include D in
lemma score_bound (hF : 0 ≤ F) (i : Fin T) (y : Row T) :
    |Ridge.image W (J.C (unit i)) y| ≤ F := by
  apply le_of_sq_le_sq _ hF
  rw [sq_abs]
  have cs : Ridge.image W (J.C (unit i)) y ^ 2 ≤ norm2 (W y)*norm2 (J.C (unit i)) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W y) (J.C (unit i))
  exact cs.trans ((mul_le_mul (D.sup y) (norm_filter J i) (nn_norm _) (sq_nonneg _)).trans_eq (mul_one _))

#print axioms variance
end High
end

/-! ## 7. Finite reduction to the three model requirements -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
def stepScale (n T : ℕ) (H : ℝ) := H*Real.sqrt ((T:ℝ)/n)
def Candidate (Q : Channel T) (n : ℕ) (β Z c u : ℝ) :=
  ∃ (A M : Mat T) (W : Scores T) (τ : ℝ)
    (J : Ridge.FilterMap (P Q) (err Q A W) τ) (i : Fin T),
      Design Q A W M Z Z Z c ∧ 1-u ≤ A i i ∧ J.loss n (omegaN n β) M i ≤ u^2

def Accept (Q : Channel T) (n : ℕ) (β H m δ : ℝ) : Prop :=
  ∃ (r : ℝ) (D : Model Q r), H^2-δ ≤ (n:ℝ)/T*r^2 ∧
      (n:ℝ)*D.g.energy ≤ (H*m+δ)^2 ∧ D.delta n β ≤ δ

structure Slack (H m δ Z c R u : ℝ) : Prop where
  pos : 0 < u
  small : u*Z ≤ 1/2
  mean : 0 < 1-u-Z*u
  sig : H^2-δ ≤ H^2*((1-u-Z*u)/(1+u*Z))^2
  info : (1+2*(u*Z))*H^2*((1+u)*c^2+(u+u^2)*Z^2) ≤ (H*m+δ)^2
  close : Real.sqrt (H^2 * (R*u^2))/2 + u ≤ δ

lemma signal_le {s H u c Z v : ℝ} (hn : 0 < n) (ht : 0 < T)
    (hs : s = stepScale n T H) (hv : 1-u-Z*u ≤ v)
    (hc : 1 ≤ c) (hc' : c ≤ 1+u*Z) (hm : 0 < 1-u-Z*u) :
    H^2*((1-u-Z*u)/(1+u*Z))^2 ≤ (n:ℝ)/T*(s*v/c)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hcp : 0 < c := by linarith
  have g := (div_le_div_of_nonneg_left hm.le hcp hc').trans (div_le_div_of_nonneg_right hv hcp.le)
  have hr := pow_le_pow_left₀ (div_nonneg hm.le (hcp.le.trans hc')) g 2
  refine (mul_le_mul_of_nonneg_left hr (sq_nonneg H)).trans_eq ?_
  rw [hs,stepScale,div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma close_scale {H s c b R u : ℝ} (hn : 0 < n) (hs : s = stepScale n T H)
    (hc : 1 ≤ c) (hb : 0 ≤ b) (he : ((n:ℝ)*T)*b ≤ R*u^2) :
    (n:ℝ)^2 * (s/c)^2 * b ≤ H^2 * (R*u^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have g : (s/c)^2 ≤ s^2 := by
    rw [div_pow]
    exact div_le_self (by positivity) (by nlinarith)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (sq_nonneg (n:ℝ))) hb).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg H))
  rw [hs,stepScale,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp)

theorem realize {β Z c u H m δ R : ℝ}
    (hn : 0 < n) (ht : 0 < T) (hb : 0 < β) (hz : 0 ≤ Z) (hh : 0 < H)
    (hR : 1 ≤ R) (hr : (n:ℝ)*omegaN n β ≤ R)
    (hs : stepScale n T H ≤ u) (htail : remainder n T β ≤ u)
    (sl : Slack H m δ Z c R u) (ha : Candidate Q n β Z c u) :
    Accept Q n β H m δ := by
  obtain ⟨A,M,W,τ,J,i,D,hii,loss⟩ := ha
  let x := J.C (unit i)
  let v := act A x
  let w := Ridge.image W x
  let s := stepScale n T H
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hs0 : 0 < s := by unfold s stepScale;positivity
  have hu := sl.pos
  have ho : 0 ≤ omegaN n β := by unfold omegaN;positivity
  have hm := (move_le J i ho).trans loss
  have hv : 1-u-Z*u ≤ v i :=
    (show 1-u-Z*u ≤ A i i-Z*u by linarith only [hii]).trans (steady D J i hu.le hz hm)
  have hsig := sl.mean.trans_le hv
  have hd := adjust_bound s v
  have had : adjust s v ≤ 1+u*Z := by
    have g : norm2 v ≤ Z^2 :=
      (D.op x).trans ((mul_le_mul_of_nonneg_left (norm_filter J i) (sq_nonneg Z)).trans_eq (mul_one _))
    have f := hd.2.trans (mul_le_mul (pow_le_pow_left₀ hs0.le hs 2) g (nn_norm v) (sq_nonneg _))
    rw [← mul_pow] at f
    linarith only [le_of_sq_le_sq f (by positivity)]
  have hw (y : Row T) : s*|w y| ≤ u*Z :=
    mul_le_mul hs (score_bound D J hz i y) (abs_nonneg _) hu.le
  obtain ⟨D',hi,hgap⟩ := make_model Q v w i hsig hs0 sl.small (by positivity) (D.center x) hw
  refine ⟨_,D',sl.sig.trans (signal_le hn ht rfl hv hd.1 had sl.mean),?_,?_⟩
  · have he : (n:ℝ)*s^2 = H^2*(T:ℝ) := by
      unfold s
      rw [stepScale,mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
    refine (mul_le_mul_of_nonneg_left hi hn'.le).trans (le_trans ?_ sl.info)
    have hvar : (T:ℝ) * Ridge.inner (P Q) w w ≤ _ := variance D J i hu hm
    calc
      _ = (1+2*(u*Z)) * ((n:ℝ)*s^2) * Ridge.inner (P Q) w w := by ring
      _ = (1+2*(u*Z))*H^2 * ((T:ℝ)*Ridge.inner (P Q) w w) := by rw [he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvar (by positivity)
  · let f := coeff Q (Ridge.image (err Q A W) x)
    have hg (I : Finset (Fin T)) :
        walshGap (D'.g.tilt 1 (by norm_num)) (D'.f.report Q 1 (by norm_num)) I =
          -(s/adjust s v)* f I := by
      unfold f coeff
      rw [err_image]
      exact hgap I
    have g := (level_bound D J ho hr hR i).trans
      (mul_le_mul_of_nonneg_left loss (zero_le_one.trans hR))
    have ha := close_scale (s:=s) (H:=H) hn rfl hd.1
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)) g
    exact (delta_le D' hb.le f hg ha).trans ((add_le_add le_rfl htail).trans sl.close)

#print axioms realize
end High
end

/-! ## 8. The two endpoints of the gain band -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap

lemma enlarge {A M : Mat T} {W : Scores T} {L F G Z c : ℝ}
    (d : Design Q A W M L F G h) (hl : L^2 ≤ Z^2) (hf : F^2 ≤ Z^2)
    (hg : G^2 ≤ Z^2) (hh : h^2 ≤ c^2) : Design Q A W M Z Z Z c :=
  ⟨fun x => (d.op x).trans (mul_le_mul_of_nonneg_right hl (nn_norm x)),
   fun y => (d.sup y).trans hf,d.cen,fun i => (d.var i).trans hh,
   fun x => (d.quad x).trans (mul_le_mul_of_nonneg_right hg (nn_norm x)), d.first⟩

def truncate (I : Finset (Fin T)) : Mat T :=
  fun i j => if i ∈ I then unit i j else 0
def little (I : Finset (Fin T)) (μ : Fin T → ℝ) (j : Fin T) :=
  if j ∈ I then Real.sqrt T * μ j else 0

lemma zero_design (hc : Calibrated Q μ) (I : Finset (Fin T)) :
    Design Q (truncate I) (fun _ _ => 0) (fun j t => little I μ j * unit j t) 1 0 0 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [one_pow,one_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ I
    · simp [act,ip,truncate,hj,unit,ite_mul]
    · simp [act,ip,truncate,hj,sq_nonneg]
  · intro y; simp [norm2]
  · intro i; simp
  · intro i; simp [Ridge.inner]
  · intro x; simp [Ridge.inner,Ridge.image,Ridge.dot]
  intro j i
  change Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (fun y => pushed Q (truncate I) y i - 0) = _
  simp only [sub_zero,pushed]
  rw [post_moment hc]
  by_cases hj : j ∈ I <;> simp [truncate,hj,little,mul_assoc]

def B0 (ε Z : ℝ) := 2*(Real.exp ε * Z^2 + Z^2)
def regularizer (T n : ℕ) := 1/((T:ℝ)*Real.sqrt ((T:ℝ)/n))

lemma ridge {A : Mat T} {W : Scores T} (ht : 0 < T) (hn : 0 < n) :
    Nonempty (Ridge.FilterMap (P Q) (err Q A W) (regularizer T n)) := by
  exact Ridge.exists_filter _ (uniformAverage_nonneg Q)
    (by unfold regularizer;positivity)

variable {β R Z c u α : ℝ}

structure Allowed (Q : Channel T) (μ : Fin T → ℝ) (n : ℕ) (γ K ε β R : ℝ) : Prop where
  ht : 0 < T
  hn : 0 < n
  hp : PureLDP Q ε
  hc : Calibrated Q μ
  hf : Faces Q γ
  hg : 0 < γ
  hk : 2 ≤ K
  ho : 0 ≤ omegaN n β
  hu : omegaN n β * T ≤ 1
  hr : n * omegaN n β ≤ R

lemma zero_case {η : ℝ} (a : Allowed Q μ n γ K ε β R)
    (hz : 1 ≤ Z) (hu : 0 < u) (he : 0 < η)
    (ha : 0 < α) (hi : α ≤ ((band (q Q K μ) (0-η) (0+η)).card:ℝ)/T)
    (hcost : (B0 ε Z+R^2*Real.exp 1)*Real.sqrt ((T:ℝ)/n)/α + η^2 ≤ u^2) :
    Candidate Q n β Z c u := by
  let I := band (q Q K μ) (0-η) (0+η)
  have d := enlarge (c:=c) (Z:=Z) (zero_design a.hc I)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith [sq_nonneg c])
  obtain ⟨J⟩ := ridge (Q:=Q) (A:=truncate I) (W:=fun _ _ => 0) a.ht a.hn
  have g (j : Fin T) : |little I μ j| ≤ η := by
    by_cases hj : j ∈ I
    · have hj' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      rw [zero_add] at hj'
      have hd := pos_d a.hf a.hg a.hk j
      have hd' := Real.sqrt_le_one.mpr (bounds a.hf a.hg a.hk j).2
      have he' := (div_lt_iff₀ (Real.sqrt_pos.mpr hd)).mp hj'
      rw [little,ite_eq_left hj,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (a.hc j).1.le)]
      exact he'.le.trans (mul_le_of_le_one_right he.le hd')
    · simp [little,hj,he.le]
  obtain ⟨i,hj,hb⟩ := J.zero_target (total Q) a.ht a.hn a.ho a.hu a.hr
    (d.budget a.hp) rfl I ha hi (little I μ) g
  refine ⟨_,_,_,_,J,i,d,?_,hb.trans hcost⟩
  simp [truncate,hj,unit,hu.le]

lemma pos_case {b η : ℝ} (a : Allowed Q μ n γ K ε β R)
    (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hb : b ≤ c) (he : 0 < η) (he' : η < b) (hband : 1-u ≤ (b-η)/(b+η))
    (ha : 0 < α) (hi : α ≤ ((band (q Q K μ) (b-η) (b+η)).card:ℝ)/T)
    (hcost : ((B0 ε Z+R^2*Real.exp 1)*Real.sqrt ((T:ℝ)/n)
        + (2*(b-η)^2*K^2/γ)*fraction (q Q K μ) (b-η))/α ≤ u^2) :
    Candidate Q n β Z c u := by
  let I := band (q Q K μ) (b-η) (b+η)
  have h := sub_pos.mpr he'
  have hK : 0 < K := by linarith [a.hk]
  have hγ := a.hg
  have hs := pow_le_pow_left₀ h.le (show b-η ≤ c by linarith) 2
  have d := enlarge (Z:=Z) (positive_design a.hc a.hf a.hg a.hk h a.ht)
    (pow_le_pow_left₀ (by positivity) hl 2)
    (by rw [Real.sq_sqrt (by positivity)];exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hf)
    (by rw [Real.sq_sqrt (by positivity)];exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hg) hs
  obtain ⟨J⟩ := ridge (Q:=Q) (A:=means Q K μ (b-η)) (W:=proxy Q K (b-η)) a.ht a.hn
  obtain ⟨i,hj,hj'⟩ := J.target a.hf a.hg a.hk h μ (total Q) a.ht a.hn a.ho a.hu a.hr
    (d.budget a.hp) rfl I ha hi
  refine ⟨_,_,_,_,J,i,d,?_,hj'.trans hcost⟩
  obtain ⟨hr,hl'⟩ := Finset.mem_sdiff.mp hj
  have hi' : b-η ≤ q Q K μ i := le_of_not_gt fun h => hl' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Spectral.signal a.hf a.hg a.hk hi']
  exact hband.trans (div_le_div_of_nonneg_left h.le (h.trans_le hi') (Finset.mem_filter.mp hr).2.le)

#print axioms zero_case
#print axioms pos_case
end High
end

/-! ## 9. Slack and vanishing remainders -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

lemma some_slack {H m δ c : ℝ} (R Z : ℝ) (hd : 0 < δ) (hc : H^2*c^2 < (H*m+δ)^2) :
    ∃ u : ℝ, Slack H m δ Z c R u := by
  have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), u*Z < 1/2 :=
    (show ContinuousAt (fun u : ℝ => u*Z) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), 0 < 1-u-Z*u :=
    (show ContinuousAt (fun u : ℝ => 1-u-Z*u) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), H^2-δ < H^2*((1-u-Z*u)/(1+u*Z))^2 :=
    (show ContinuousAt (fun u : ℝ => H^2*((1-u-Z*u)/(1+u*Z))^2) 0 by
      fun_prop (disch:=norm_num)).eventually (lt_mem_nhds (by simpa using hd))
  have h4 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), (1+2*(u*Z))*H^2*((1+u)*c^2+(u+u^2)*Z^2) < (H*m+δ)^2 :=
    (show ContinuousAt (fun u : ℝ => (1+2*(u*Z))*H^2*((1+u)*c^2+(u+u^2)*Z^2)) 0 by
      fun_prop).eventually (gt_mem_nhds (by simpa using hc))
  have h5 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), Real.sqrt (H^2 * (R*u^2))/2 + u < δ :=
    (show ContinuousAt (fun u : ℝ => Real.sqrt (H^2 * (R*u^2))/2 + u) 0 by
      fun_prop).eventually (gt_mem_nhds (by simpa using hd))
  have h := (h1.and (h2.and (h3.and (h4.and h5)))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨u,hu,h1',h2',h3',h4',h5'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from
    self_mem_nhdsWithin).and h).exists
  exact ⟨u,hu,h1'.le,h2',h3'.le,h4'.le,h5'.le⟩

lemma omega_bounds {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (hn : 0 < n) :
    0 ≤ omegaN n β ∧ (n:ℝ)*omegaN n β ≤ 2/β := by
  unfold omegaN
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_sub hn,Nat.cast_one,← div_eq_mul_inv]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by nlinarith) hb]
  linarith

lemma rsmall {N t : ℕ → ℕ} {β : ℝ} (hb : 0 < β)
    (hn : Tendsto N atTop atTop) (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    Tendsto (fun j => remainder (N j) (t j) β) atTop (𝓝 0) := by
  let a := β/24
  have ha : 0 < a := by unfold a; positivity
  have hm : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (hm.const_mul_atTop ha)).div_const (a^2)
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun j => by unfold remainder;positivity
  filter_upwards [hm.eventually (eventually_ge_atTop 2),hr.eventually (gt_mem_nhds zero_lt_one)]
    with j hj hx
  have hp : 0 < (N j:ℝ) := by linarith
  have hj' : 1 ≤ N j := by exact_mod_cast (show 1 ≤ (N j:ℝ) by linarith)
  have hle : (t j:ℝ) ≤ N j := by
    unfold aspectRatio at hx
    exact le_of_lt ((div_lt_one hp).mp hx)
  change _ ≤ (a * N j)^2 * Real.exp (-(a*N j))/a^2
  have he : (a * N j)^2 * Real.exp (-(a*N j))/a^2 =
      (N j:ℝ)*N j*Real.exp (-(a*N j)) := by field_simp
  rw [he,remainder,Nat.cast_sub hj',Nat.cast_one]
  gcongr
  unfold a
  nlinarith

#print axioms some_slack
#print axioms rsmall
end High
end

/-! ## 10. Selection along every subsequence -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

section
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β R Z c u a : ℝ}

theorem frequent (ht : ∀ j, 0 < t j)
    (hC : ∀ j, Calibrated (p j) (m j))
    (hA : ∀ᶠ j in atTop, Allowed (p j) (m j) (N j) γ K ε β R)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0))
    (hc : 0 < c) (hac : a < c)
    (hm : ∀ᶠ j in atTop, (∑ i, q (p j) K (m j) i) / (t j:ℝ) ≤ a)
    (hz : 1 ≤ Z) (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hu : 0 < u) :
    ∃ᶠ j in atTop, Candidate (p j) (N j) β Z c u := by
  let v := fun j => q (p j) K (m j)
  have hn : ∀ᶠ j in atTop, ∀ i, 0 ≤ v j i :=
    Eventually.of_forall fun j i => div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) ((hC j) i).1.le) (Real.sqrt_nonneg _)
  obtain ⟨b,h0,hb,h⟩ := threshold v ht hn hac hc hm
  have hs := hr.sqrt.const_mul (B0 ε Z+R^2*Real.exp 1)
  rw [Real.sqrt_zero,mul_zero] at hs
  rcases h0.eq_or_lt with e|e
  · subst b
    obtain ⟨η,he,he'⟩ := exists_between hu
    obtain ⟨_,α,ha,hj⟩ := h η he
    have hlim := (hs.div_const α).add_const (η^2)
    rw [zero_div,zero_add] at hlim
    have hu' : η^2 < u^2 := by nlinarith
    refine (hj.and_eventually (hA.and (hlim.eventually (gt_mem_nhds hu')))).mono ?_
    rintro j ⟨hi,ha',hcost⟩
    exact zero_case ha' hz hu he ha hi hcost.le
  · have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), 1-u < (b-η)/(b+η) :=
      ((show ContinuousAt (fun z : ℝ => (b-z)/(b+z)) 0 by
        fun_prop (disch:=positivity)).eventually
        (lt_mem_nhds (by simp [div_self e.ne',hu]))).filter_mono nhdsWithin_le_nhds
    obtain ⟨η,he,he',hh⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from
      self_mem_nhdsWithin).and (((gt_mem_nhds e : ∀ᶠ x in 𝓝 (0:ℝ), x < b).filter_mono
        nhdsWithin_le_nhds).and h1)).exists
    obtain ⟨hx,α,ha,hj⟩ := h η he
    have hlim := (hs.add (hx.const_mul (2*(b-η)^2*K^2/γ))).div_const α
    rw [mul_zero,zero_add,zero_div] at hlim
    refine (hj.and_eventually (hA.and
      (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hu))))).mono ?_
    rintro j ⟨hi,ha',hcost⟩
    exact pos_case ha' hl hf hg hb he he' hh.le ha hi hcost.le

theorem eventual_candidate (ht : ∀ j, 0 < t j)
    (hC : ∀ j, Calibrated (p j) (m j))
    (hA : ∀ᶠ j in atTop, Allowed (p j) (m j) (N j) γ K ε β R)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0))
    (hc : 0 < c) (hac : a < c)
    (hm : ∀ᶠ j in atTop, (∑ i, q (p j) K (m j) i) / (t j:ℝ) ≤ a)
    (hz : 1 ≤ Z) (hl : 2*K/γ ≤ Z) (hf : c^2*(2/γ) ≤ Z^2) (hg : c^2*(2*K/γ) ≤ Z^2)
    (hu : 0 < u) :
    ∀ᶠ j in atTop, Candidate (p j) (N j) β Z c u := by
  by_contra he
  obtain ⟨f,hf',hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  have h := frequent (p:=fun j => p (f j)) (m:=fun j => m (f j)) (N:=N ∘ f) (t:=t ∘ f)
    (fun j => ht (f j)) (fun j => hC (f j)) (hf'.eventually hA) (hr.comp hf')
    hc hac (hf'.eventually hm) hz hl hf hg hu
  obtain ⟨j,hj⟩ := h.exists
  exact hbad j hj

end
#print axioms eventual_candidate
end High
end

/-! ## 11. Construction and matching high-information bounds -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology
namespace High
open Spectral
variable {T n : ℕ} {Q : Channel T} {ε γ K h : ℝ} {μ : Fin T → ℝ}

section
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)}
    {m : ∀ j, Fin (t j) → ℝ} {β R Z c u a M : ℝ} {k : ℕ}

/-- For reuse if a different argument for normalized gains is available. -/
def GainBound (p : ∀ j, Channel (t j)) (m : ∀ j, Fin (t j) → ℝ) (M : ℝ) :=
  ∀ a : ℝ, M < a → ∀ᶠ K : ℝ in atTop, ∀ᶠ j in atTop,
    (∑ i, q (p j) K (m j) i) / (t j:ℝ) < a

lemma largeZ (γ K c : ℝ) : ∃ Z : ℝ, 1 ≤ Z ∧ 2*K/γ ≤ Z ∧
    c^2*(2/γ) ≤ Z^2 ∧ c^2*(2*K/γ) ≤ Z^2 := by
  obtain ⟨Z,h1,h2,h3,h4⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (2*K/γ)).and ((eventually_ge_atTop (Real.sqrt (c^2*(2/γ)))).and
      (eventually_ge_atTop (Real.sqrt (c^2*(2*K/γ))))))).exists
  refine ⟨Z,h1,h2,?_,?_⟩
  · exact (Real.sqrt_le_iff.mp h3).2
  · exact (Real.sqrt_le_iff.mp h4).2

theorem construct (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 0 < M)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, Calibrated (p j) (m j))
    (hf : ∀ᶠ j in atTop, Faces (p j) γ)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0))
    (hgain : GainBound p m M) : localModels N p ε γ M .highInformation := by
  intro H hH δ hd
  let β := (Real.exp ε)⁻¹/2*γ
  have hb : 0 < β := by unfold β;positivity
  have hb1 : β ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr he.le)
    exact (mul_le_mul (by linarith : (Real.exp ε)⁻¹/2 ≤ 1) hg' hg.le zero_le_one).trans_eq (one_mul _)
  let R := 2/β
  have hR : 1 ≤ R := (le_div_iff₀ hb).mpr (by linarith)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨c,hmc,hc'⟩ := exists_between (show M < (H*M+δ)/H by
    rw [lt_div_iff₀ hH]; linarith)
  obtain ⟨a,ha,hac⟩ := exists_between hmc
  obtain ⟨K,hK,hav⟩ := ((eventually_ge_atTop (2:ℝ)).and (hgain a ha)).exists
  obtain ⟨Z,hz,hl,h1,h2⟩ := largeZ γ K c
  have hpos := hm.trans hmc
  have hs : H^2*c^2 < (H*M+δ)^2 := by
    rw [← mul_pow]
    apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
    rw [mul_comm]
    exact (lt_div_iff₀ hH).mp hc'
  obtain ⟨u,sl⟩ := some_slack R Z hd hs
  have hN := hn.eventually (eventually_gt_atTop 0)
  have ho : ∀ᶠ j in atTop, Allowed (p j) (m j) (N j) γ K ε β R := by
    filter_upwards [hf,hN,hr.eventually (gt_mem_nhds (by positivity : 0 < 1/R))] with j hj hjn hjr
    have hw := omega_bounds hb hb1 hjn
    refine ⟨ht j,hjn,hp j,hc j,hj,hg,hK,hw.1,?_,hw.2⟩
    have hn' : 0 < (N j:ℝ) := by exact_mod_cast hjn
    have hu : R * ((t j:ℝ)/N j) ≤ 1 := (le_div_iff₀' hR0).mp hjr.le
    exact le_trans (le_of_eq (by field_simp :
      omegaN (N j) β * t j = ((N j:ℝ)*omegaN (N j) β) * ((t j:ℝ)/N j)))
      ((mul_le_mul_of_nonneg_right hw.2 (by positivity)).trans hu)
  have hA := eventual_candidate ht hc ho hr hpos hac (hav.mono fun _ h => h.le)
    hz hl h1 h2 sl.pos
  have hsmall := hr.sqrt.const_mul H
  rw [Real.sqrt_zero,mul_zero] at hsmall
  filter_upwards [ho,hA,hsmall.eventually (gt_mem_nhds sl.pos),
    (rsmall hb hn hr).eventually (gt_mem_nhds sl.pos)] with j hj hA' hs' ht'
  exact realize hj.hn hj.ht hb (zero_le_one.trans hz) hH hR hj.hr hs'.le ht'.le sl hA'

/-- Joint decoding, high-information regime. The only output assumptions
are faces and the spectral tail. No local-model hypothesis. -/
theorem high_lower (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : 0 < k)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, ∃ m, Calibrated (p j) m)
    (hf : ∀ᶠ j in atTop, Faces (p j) γ) (hs : S p)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0))
    (hD : StaticOrderTarget k N (fun j => D (p j) (N j))) :
    ((1/(4*(gaussianMomentValue ε k)^2):ℝ):EReal) ≤
      liminf (fun j => (((N j:ℝ)/t j * jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  choose m hm using hc
  have ha := construct he hg hg' (gaussianMomentValue_positive_attained he hk).1 ht hn hp hm hf hr
    (normalized_upper he hg hk ht hn ht' hp hm hf hs hD)
  exact sharp_lower he hg hg' hk hn ht' .highInformation hr hp (fun _ => hf) ha

theorem high_upper (he : 0 < ε) (hk : 0 < k) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ∃ q : ∀ j, MaskLaw (t j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ m, Calibrated (q j).channel m) ∧
        Faces (q j).channel 1 ∧ fourth (q j).channel ≤ 3*(t j:ℝ)^2) ∧
      S (fun j => (q j).channel) ∧
      StaticOrderTarget k N (fun j => D (q j).channel (N j)) ∧
      FeedbackOrderTarget k N (fun j => Dfb (q j) (N j)) ∧
      Tendsto (fun j => (N j:ℝ)/t j * jointRisk (N j) (q j).channel)
        atTop (𝓝 (1/(4*(gaussianMomentValue ε k)^2))) := by
  obtain ⟨q,hq,hD,hf,hL⟩ := mask_upper he hk hpos hn ht .highInformation hr
  exact ⟨q,hq,of_fourth (L:=3) (fun j => (hpos j).2)
    (Eventually.of_forall fun j => (hq j).2.2.2),hD,hf,hL⟩

end
#print axioms construct
#print axioms high_lower
#print axioms high_upper
end High
end
