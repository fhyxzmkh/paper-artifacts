import EnergyTools

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def push (Q : Channel T) (f : Row T → ℝ) (y : Row T) :=
  (∑ x, (unif T x * f x) * Q.weight x y) / P Q y
def pushedD (Q : Channel T) (V : Scores T) (y : Row T) (i : Fin T) :=
  push Q (fun x => V x i) y
def diff (Q : Channel T) (A : Mat T) (W : Scores T) (y : Row T) (i : Fin T) :=
  pushedD Q (oddD A) y i - W y i

lemma push_eq (Q : Channel T) (f : Row T → ℝ) (y : Row T) :
    P Q y * push Q f y = ∑ x, (unif T x * f x)*Q.weight x y := by
  by_cases hy : P Q y = 0
  · have ht : ∑ x, Q.weight x y = 0 := (div_eq_zero_iff.mp hy).resolve_right (cardPos T).ne'
    have hz (x : Row T) : Q.weight x y = 0 := le_antisymm
      ((Finset.single_le_sum (f:=fun z => Q.weight z y) (fun z _ => Q.nonneg z y)
        (Finset.mem_univ x)).trans_eq ht) (Q.nonneg x y)
    simp [hy,hz]
  exact mul_div_cancel₀ _ hy

lemma push_norm (hp : PureLDP Q ε) (f : Row T → ℝ) (y : Row T) :
    push Q f y ^ 2 ≤ Real.exp ε * Ridge.inner (unif T) f f := by
  have hy : 0 ≤ P Q y := uniformAverage_nonneg _ _
  rcases hy.eq_or_lt with h|h
  · rw [push,← h,div_zero]
    simpa using mul_nonneg (Real.exp_pos ε).le (Ridge.inner_pos _ unif_pos f)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=fun x => unif T x * Q.weight x y)
    (g:=fun x => unif T x * (f x * f x) * Q.weight x y)
    (r:=fun x => unif T x * f x * Q.weight x y)
    (fun x _ => mul_nonneg (unif_pos x) (Q.nonneg _ _))
    (fun x _ => mul_nonneg (mul_nonneg (unif_pos x) (mul_self_nonneg _)) (Q.nonneg _ _))
    (fun _ _ => le_of_eq (by ring))
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (pure_max hp x y) (mul_nonneg (unif_pos x) (mul_self_nonneg (f x)))
  rw [← Finset.sum_mul] at hu
  rw [show ∑ x, unif T x * Q.weight x y = P Q y from High.avg Q y] at cs
  rw [push,div_pow,div_le_iff₀ (by positivity)]
  unfold Ridge.inner
  exact (cs.trans (mul_le_mul_of_nonneg_left hu h.le)).trans_eq (by ring)

lemma push_image (Q : Channel T) (V : Scores T) (z : Fin T → ℝ) (y : Row T) :
    Ridge.image (pushedD Q V) z y = push Q (Ridge.image V z) y := by
  simp only [Ridge.image,pushedD,push,Ridge.dot,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma push_bound (hp : PureLDP Q ε) (V : Scores T) (y : Row T) (hb : 0 ≤ B)
    (hv : ∀ z, Ridge.inner (unif T) (Ridge.image V z) (Ridge.image V z) ≤ B*norm2 z) :
    norm2 (pushedD Q V y) ≤ Real.exp ε * B := by
  let z := pushedD Q V y
  have h := (push_norm hp (Ridge.image V z) y).trans
    (mul_le_mul_of_nonneg_left (hv z) (Real.exp_pos ε).le)
  rw [← push_image,show Ridge.image (pushedD Q V) z y = norm2 z by
    simp only [Ridge.image,Ridge.dot,norm2,sq,z]] at h
  change norm2 z ≤ _
  rcases (nn_norm z).eq_or_lt with hz|hz
  · rw [← hz];positivity
  exact le_of_mul_le_mul_right (by linarith only [h]) hz

lemma cost_budget {V : Scores T} (h : ∀ y, norm2 (V y) ≤ B) : budget Q V ≤ B := by
  rw [budget_eq]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (show 0 ≤ P Q y from uniformAverage_nonneg _ _)).trans_eq ?_
  rw [← Finset.sum_mul,High.total,one_mul]

lemma push_first (hc : Calibrated Q μ) (A : Mat T) (i j : Fin T) :
    Ridge.inner (P Q) (fun y => sign (y j)) (fun y => pushedD Q (oddD A) y i) =
      μ j * A j i := by
  have e (y : Row T) : P Q y * (sign (y j) * pushedD Q (oddD A) y i) =
      ∑ x, unif T x * oddD A x i * (Q.weight x y * sign (y j)) := by
    rw [mul_left_comm,pushedD,push_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold Ridge.inner
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,(hc j).2]
  rw [← odd_moment A i j,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def budgetV (ε L : ℝ) := 2*(Real.exp ε*budgetD L + L^2)
lemma bD (L : ℝ) : 0 ≤ budgetD L := by unfold budgetD;positivity
lemma bV (ε L : ℝ) : 0 ≤ budgetV ε L := by have := bD L;unfold budgetV; positivity

variable {A M : Mat T} {W : Scores T}
lemma diff_bound (ha : MatrixBound A L) (hd : Design Q A W M L L L h) (hp : PureLDP Q ε) :
    budget Q (diff Q A W) ≤ budgetV ε L := by
  apply cost_budget
  intro y
  have h := push_bound hp (oddD A) y (bD L) ha.odd_bound
  refine le_trans (b:=2*(norm2 (pushedD Q (oddD A) y)+norm2 (W y))) ?_
    (mul_le_mul_of_nonneg_left (add_le_add h (hd.sup y)) (by norm_num))
  unfold norm2
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold diff
  nlinarith only [sq_nonneg (pushedD Q (oddD A) y i+W y i)]

lemma diff_first (hd : Design Q A W M L L L h) (hc : Calibrated Q μ) (j i : Fin T) :
    Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j)) (fun y => diff Q A W y i) = M j i := by
  rw [← hd.first]
  have he : Ridge.inner (P Q) (fun y => sign (y j)) (fun y => pushedD Q (oddD A) y i) =
    Ridge.inner (P Q) (fun y => sign (y j)) (fun y => pushed Q A y i) :=
    (push_first hc A i j).trans (post_moment hc (col A i) j).symm
  unfold Ridge.inner at *
  simp only [diff,err,mul_sub,Finset.sum_sub_distrib,he]

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
variable {A M : Mat T} {W : Scores T} {τ : ℝ}
    (D : Design Q A W M L L L h) (hc : Calibrated Q μ)
    (J : Ridge.FilterMap (P Q) (diff Q A W) τ)

include D hc in
lemma moment (x : Fin T → ℝ) (j : Fin T) :
    Real.sqrt T * Ridge.inner (P Q) (fun y => sign (y j))
      (Ridge.image (diff Q A W) x) = Ridge.dot (M j) x := by
  rw [inner_image,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,diff_first D hc]

include D hc in
lemma level_one (i : Fin T) :
    (T:ℝ) * ∑ j : Fin T, (coeff Q (Ridge.image (diff Q A W) (J.C (unit i))) {j})^2 =
       J.drift M i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← moment D hc,mul_pow,Real.sq_sqrt (Nat.cast_nonneg T)]
  simp [coeff,show walshChar {j} = (fun y : Row T => sign (y j)) from
    funext (fun _ => walshChar_singleton _ _)]

include D hc in
lemma level_bound {ω R : ℝ} (ho : 0 ≤ ω) (hr : (n:ℝ)*ω ≤ R) (hR : 1 ≤ R) (i : Fin T) :
    ((n:ℝ)*T) * (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
      (coeff Q (Ridge.image (diff Q A W) (J.C (unit i))) I)^2 * ω^I.card) ≤
    R * J.loss n ω M i := by
  rw [split_levels]
  let z := ∑ j : Fin T, (coeff Q (Ridge.image (diff Q A W) (J.C (unit i))) {j})^2
  change _ * (ω * z + J.higher ω i) ≤ _
  have hv : 0 ≤ J.higher ω i := Finset.sum_nonneg fun I _ =>
    mul_nonneg (by unfold Ridge.mass;split <;> positivity) (sq_nonneg _)
  have he : (T:ℝ)*z = J.drift M i := level_one D hc J i
  have hz : 0 ≤ z := by unfold z;positivity
  have hm : 0 ≤ J.movement i := Ridge.dot_pos _
  unfold Ridge.FilterMap.loss
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (T:ℝ)*z by positivity),
    mul_nonneg (zero_le_one.trans hR) hm,
    mul_le_mul_of_nonneg_right hR (show 0 ≤ (n:ℝ)*T*J.higher ω i by positivity)]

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


end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
variable {A M : Mat T} {W : Scores T} {τ : ℝ}

def baseIn (A : Mat T) (i : Fin T) (x : Row T) := unif T x * (1+evenD A x i)
def start (A : Mat T) (i : Fin T) (x : Row T) := unif T x * oddD A x i
def tilt (A : Mat T) (z : Fin T → ℝ) (x : Row T) := unif T x * Ridge.image (oddD A) z x
def fixC (A : Mat T) (i : Fin T) (z : Fin T → ℝ) := repairC (start A i) (tilt A z)

lemma signal_exact (A : Mat T) (z : Fin T → ℝ) (j : Fin T) :
    (∑ x, tilt A z x * sign (x j)) = act A z j := by
  simp only [tilt,Ridge.image,Ridge.dot,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← odd_moment A i j,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma fix_bounds (ha : MatrixBound A L) (i : Fin T) (z : Fin T → ℝ) :
    1 ≤ fixC A i z ∧ (fixC A i z-1)^2 ≤ budgetD L * norm2 (unit i-z) := by
  let f := Ridge.image (oddD A) (unit i-z)
  have he (x : Row T) : |tilt A z x - start A i x| = unif T x * |f x| := by
    have g : f x = oddD A x i - Ridge.image (oddD A) z x := by
      simp [f,Ridge.image,Ridge.dot,unit,mul_sub,Finset.sum_sub_distrib,mul_ite]
    rw [tilt,start,← mul_sub,abs_mul,abs_of_nonneg (unif_pos x),g,abs_sub_comm]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=unif T) (g:=fun x => unif T x * (f x * f x))
    (r:=fun x => unif T x * |f x|) (fun x _ => unif_pos x)
    (fun x _ => mul_nonneg (unif_pos x) (mul_self_nonneg _))
    (fun _ _ => le_of_eq (by rw [mul_pow,sq_abs];ring))
  rw [unif_one,one_mul] at cs
  unfold fixC repairC
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  simp only [add_sub_cancel_left,he]
  exact cs.trans (ha.odd_bound _)

lemma actual_path (ha : MatrixBound A L) (i : Fin T) (z : Fin T → ℝ) :
    ∃ f : Path i (act A z i/fixC A i z),
      (∀ x, f.a x = (baseIn A i x + |tilt A z x-start A i x|)/fixC A i z) ∧
      ∀ x, f.u x = tilt A z x / fixC A i z := by
  refine repaired_path (baseIn A i) (start A i) (tilt A z) (even_mass A i) ?_ ?_ ?_ ?_ ?_
  · intro x
    simp only [baseIn,evenD,rev_invol,unif];ring
  · intro x
    simp only [start,oddD,rev_invol,unif];ring
  · intro x
    have h (k : Fin T) : oddD A (Sprint.neg x) k = -oddD A x k := by
      rw [oddD,rev_invol,oddD];ring
    simp only [tilt,unif,Ridge.image,Ridge.dot,h,neg_mul,Finset.sum_neg_distrib,mul_neg]
  · intro x
    rw [start,abs_mul,abs_of_nonneg (unif_pos x)]
    exact mul_le_mul_of_nonneg_left (dominated ha.coord i x) (unif_pos x)
  · rw [signal_exact];rfl

lemma diff_image (Q : Channel T) (A : Mat T) (W : Scores T) (z : Fin T → ℝ) :
    Ridge.image (diff Q A W) z =
      fun y => push Q (Ridge.image (oddD A) z) y - Ridge.image W z y := by
  funext y
  rw [← push_image]
  simp only [Ridge.image,diff,Ridge.dot,sub_mul,Finset.sum_sub_distrib]

lemma base_report (Q : Channel T) (A : Mat T) (i : Fin T) (y : Row T) :
    (∑ x, baseIn A i x * Q.weight x y) =
      P Q y + P Q y * pushedD Q (evenD A) y i := by
  rw [pushedD,push_eq]
  simp only [baseIn,mul_add,mul_one,add_mul,Finset.sum_add_distrib]
  rw [show (∑ x, unif T x * Q.weight x y) = P Q y from High.avg Q y]

lemma local_path {z : Fin T → ℝ} {i : Fin T} (ha : MatrixBound A L)
    (hp : PureLDP Q ε) :
    ∃ f : Path i (act A z i / fixC A i z),
      (∀ y, ∑ x, f.u x * Q.weight x y =
        1/fixC A i z * (P Q y * push Q (Ridge.image (oddD A) z) y)) ∧
      ∀ y, let p := (f.report Q 0 (by norm_num)).weight y
           P Q y ≤ Real.exp ε * p ∧
           P Q y + P Q y * pushedD Q (evenD A) y i ≤ fixC A i z * p := by
  obtain ⟨f,hf,hu⟩ := actual_path ha i z
  have hc : 0 < fixC A i z := zero_lt_one.trans_le (fix_bounds ha i z).1
  refine ⟨f,?_,?_⟩
  · intro y
    rw [push_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hu,tilt];ring
  intro y p
  constructor
  · exact (inv_mul_le_iff₀ (Real.exp_pos ε)).mp
      (Input.lower (f.prior 0 (by norm_num)).choose Q hp y)
  dsimp [p]
  rw [report_eq,zero_mul,add_zero,← base_report,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc,hf,mul_div_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (Q.nonneg x y)

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def mixLoss (Q : Channel T) (d a : Row T → ℝ) :=
  ∑ y, P Q y * (|d y| * (a y)^2)

lemma tilt_row (p : MaskLaw T) (w a d : Row T → ℝ) {c u : ℝ} (hc : 1 ≤ c)
    (hu : 0 < u) (hu' : u ≤ 1/2) (hr : 0 < R)
    (hb : ∀ y, P Q y ≤ R * p.weight y)
    (he : ∀ y, P Q y + P Q y * d y ≤ c * p.weight y)
    (hw : ∀ y, R * |w y| ≤ u)
    (hm : ∑ y, P Q y * w y = 0) :
    ∃ g : LinearRow T, g.base = p ∧ (∀ y, g.z y = 1/c * (P Q y*w y)) ∧
      g.energy ≤ (1+2*u) * ((1+u)*(Ridge.inner (P Q) a a + R*mixLoss Q d a)
        + (1+1/u)*R*Ridge.inner (P Q) (a-w) (a-w)) := by
  have hc' : 0 < c := by linarith
  let b := fun y => P Q y/(c*p.weight y)
  have hn (y : Row T) : 0 ≤ b y :=
    div_nonneg (uniformAverage_nonneg Q y) (mul_nonneg hc'.le (p.nonneg _))
  have hR (y : Row T) : b y ≤ R := by
    rcases (p.nonneg y).eq_or_lt with hz|hz
    · simp [b,← hz,hr.le]
    exact (div_le_iff₀ (mul_pos hc' hz)).mpr
      ((hb y).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz.le hc) hr.le))
  have hD (y : Row T) : b y ≤ 1 + R * |d y| := by
    have h : b y + b y * d y ≤ 1 := by
      rcases (p.nonneg y).eq_or_lt with hz|hz
      · simp [b,← hz]
      unfold b
      rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ (mul_pos hc' hz),one_mul]
      exact he y
    linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs (d y)) (hn y),
      mul_le_mul_of_nonneg_right (hR y) (abs_nonneg (d y))]
  let v := fun y => b y * w y
  have hv (y : Row T) : |v y| ≤ u := by
    rw [show v y = b y * w y from rfl,abs_mul,abs_of_nonneg (hn y)]
    exact (mul_le_mul_of_nonneg_right (hR y) (abs_nonneg _)).trans (hw y)
  have hz (y : Row T) : p.weight y * v y = 1/c * (P Q y*w y) := by
    rcases (p.nonneg y).eq_or_lt with h|h
    · have he' := hb y
      rw [← h,mul_zero] at he'
      rw [← h,zero_mul,le_antisymm he' (uniformAverage_nonneg Q y),zero_mul,mul_zero]
    unfold v b
    field_simp
  have h0 : ∑ y, p.weight y * v y = 0 := by simp only [hz,← Finset.mul_sum,hm,mul_zero]
  let g : LinearRow T := ⟨p,v,h0,fun y => (hv y).trans hu'⟩
  refine ⟨g,rfl,hz,?_⟩
  have point (y : Row T) :
      p.weight y * |v y|^2 + 2*(p.weight y * |v y|^3) ≤
      (1+2*u) * ((1+u)*(P Q y*(a y*a y) + R*(P Q y*(|d y| * a y^2)))
         + (1+1/u)*R*(P Q y*((a y-w y)*(a y-w y)))) := by
    have hy : 0 ≤ P Q y := uniformAverage_nonneg Q _
    have ht := mul_le_mul_of_nonneg_right (hv y)
      (mul_nonneg (p.nonneg y) (sq_nonneg |v y|))
    have heq : p.weight y * |v y|^2 = (1/c) * (P Q y * b y * (w y)^2) := by
      rw [sq_abs,sq,← mul_assoc,hz]
      unfold v;ring
    have h1 : p.weight y * |v y|^2 ≤ P Q y * b y * (w y)^2 := by
      rw [heq]
      exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hy (hn y)) (sq_nonneg _))
        (div_le_self zero_le_one hc)
    have h2 : w y^2 ≤ (1+u)*a y^2 + (1+1/u)*(a y - w y)^2 := by
      field_simp
      nlinarith only [sq_nonneg (u*a y+(a y-w y))]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hy (hn y))
    have h4 := mul_le_mul_of_nonneg_left (hD y) (show 0 ≤ P Q y * (1+u)*a y^2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left (hR y) (show 0 ≤ P Q y*(1+1/u)*(a y-w y)^2 by positivity)
    refine le_trans (b:=(1+2*u)*(p.weight y * |v y|^2)) (by linarith only [ht]) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h1,h3,h4,h5]
  unfold LinearRow.energy LinearRow.moment Ridge.inner mixLoss
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Pi.sub_apply]
  exact Finset.sum_le_sum fun y _ => point y
#print axioms tilt_row
end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

def fourthP (Q : Channel T) (W : Scores T) :=
  ∑ i, ∑ y, P Q y * W y i ^ 4
def mix (Q : Channel T) (A : Mat T) (W : Scores T) (i : Fin T) :=
  mixLoss Q (fun y => pushedD Q (evenD A) y i) (fun y => W y i)

lemma mix_nn (Q : Channel T) (A : Mat T) (W : Scores T) (i : Fin T) :
    0 ≤ mix Q A W i := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (uniformAverage_nonneg _ _) (mul_nonneg (abs_nonneg _) (sq_nonneg _))

lemma mix_bound {A : Mat T} (ha : MatrixBound A L) (hp : PureLDP Q ε) (W : Scores T) :
    (∑ i, mix Q A W i)^2 ≤ Real.exp ε * budgetD L * fourthP Q W := by
  let v := pushedD Q (evenD A)
  have hs : budget Q v ≤ Real.exp ε * budgetD L :=
    cost_budget (fun y => push_bound hp _ y (bD L) ha.even_bound)
  have g := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Finset.univ)
    (f:=fun p : Fin T × Row T => P Q p.2 * (v p.2 p.1 * v p.2 p.1))
    (g:=fun p => P Q p.2 * W p.2 p.1 ^4)
    (r:=fun p => P Q p.2 * (|v p.2 p.1| * (W p.2 p.1)^2))
    (fun p _ => mul_nonneg (uniformAverage_nonneg Q _) (mul_self_nonneg _))
    (fun p _ => mul_nonneg (uniformAverage_nonneg Q _) (by positivity))
    (fun _ _ => le_of_eq (by rw [mul_pow,mul_pow,sq_abs];ring))
  simp only [Fintype.sum_prod_type] at g
  exact g.trans (mul_le_mul_of_nonneg_right hs
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (uniformAverage_nonneg Q _) (by positivity)))

lemma fourth_nn (Q : Channel T) : 0 ≤ fourth Q := Finset.sum_nonneg fun _ _ =>
  mul_nonneg (uniformAverage_nonneg Q _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (uniformAverage_nonneg Q _) (by positivity))

def momentRatio (Q : Channel T) := fourth Q / (T:ℝ)^3
lemma mr_nn (Q : Channel T) : 0 ≤ momentRatio Q :=
  div_nonneg (fourth_nn Q) (by positivity)

theorem proxy_fourth (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    {c : ℝ} (hh : h^2 ≤ c^2) (ht : 0 < T) :
    fourthP Q (proxy Q K h) ≤ (c^2*(2/γ))^2 * Real.sqrt (momentRatio Q) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  let z := fun y i => ip (H Q K i) (Positive.signs y)
  have he (y : Row T) (i : Fin T) :
      proxy Q K h y i ^ 2 ≤ (c^2*(2/γ))/(T:ℝ) * (z y i)^2 := by
    have hd := pos_d hf hg hk i
    rw [proxy,mul_pow,div_pow,div_pow,Real.sq_sqrt ht'.le,Real.sq_sqrt hd.le]
    have g : 1 / Spectral.d Q K i ≤ 2/γ := by
      rw [div_le_div_iff₀ hd hg];linarith [(bounds hf hg hk i).1]
    have hu := mul_le_mul hh g (by positivity) (sq_nonneg c)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hu ht'.le) (sq_nonneg (z y i)))
    unfold z
    ring
  have hs : (∑ i, ∑ y, P Q y * z y i^4) ≤ (T:ℝ)^2 * Real.sqrt (momentRatio Q) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mr_nn Q)]
    exact (fourth_bound Q K).trans_eq (by unfold momentRatio;field_simp)
  let u := (c^2*(2/γ))/(T:ℝ)
  refine le_trans (b:=u^2 * (∑ i, ∑ y, P Q y * z y i^4)) ?_ ?_
  · unfold fourthP
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm (u^2)]
    apply mul_le_mul_of_nonneg_left _ (uniformAverage_nonneg Q _)
    have g := pow_le_pow_left₀ (sq_nonneg _) (he y i) 2
    unfold u
    convert g using 1 <;> ring
  · exact (mul_le_mul_of_nonneg_left hs (sq_nonneg u)).trans_eq (by unfold u;field_simp)

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
variable {A M : Mat T} {W : Scores T} {τ C u v β : ℝ}
    (J : Ridge.FilterMap (P Q) (diff Q A W) τ)

def scoreEnergy (u R L h v : ℝ) :=
  (1+2*u)*((1+u)*(h^2+R*v^2)+(1+1/u)*R*(L^2*v^2))

theorem model (hp : PureLDP Q ε) (d : Design Q A W M L L L h)
    (ha : MatrixBound A L) (hu : 0 < u) (hu' : u ≤ 1/2)
    (i : Fin T) (z : Fin T → ℝ) (hi : 0 < act A z i)
    (hw : ∀ y, Real.exp ε * |Ridge.image W z y| ≤ u)
    (hmove : norm2 (unit i-z) ≤ v^2)
    (hmix : (T:ℝ)*mix Q A W i ≤ v^2) :
    ∃ D : Model Q (act A z i / fixC A i z),
      (T:ℝ)*D.g.energy ≤ scoreEnergy u (Real.exp ε) L h v ∧
      ∀ I, walshGap (D.g.tilt 1 (by norm_num)) (D.f.report Q 1 (by norm_num)) I =
        -(1/fixC A i z)*coeff Q (Ridge.image (diff Q A W) z) I := by
  obtain ⟨f,hs,hb⟩ := local_path (i:=i) (z:=z) ha hp
  have h1 := (fix_bounds ha i z).1
  have h0 : 0 < fixC A i z := zero_lt_one.trans_le h1
  let p := f.report Q 0 (by norm_num)
  have hbase (y : Row T) : p.weight y = ∑ x, f.a x * Q.weight x y := by
    simp only [p,report_eq,zero_mul,add_zero]
  let w := Ridge.image W z
  let a := fun y => W y i
  let l := fun y => pushedD Q (evenD A) y i
  obtain ⟨g,he,hz,hE⟩ := tilt_row p w a l h1 hu hu' (Real.exp_pos ε)
    (fun y => (hb y).1) (fun y => (hb y).2) hw (d.center z)
  let D : Model Q (act A z i / fixC A i z) := ⟨i,f,g,fun y => by rw [he,hbase],by positivity⟩
  refine ⟨D,?_,fun I => ?_⟩
  · have hsub : a-w = Ridge.image W (unit i-z) := by
      funext y
      simp [a,w,Ridge.image,Ridge.dot,unit,mul_sub,Finset.sum_sub_distrib,mul_ite]
    have h2 : (T:ℝ) * Ridge.inner (P Q) (a-w) (a-w) ≤ L^2*v^2 := by
      rw [hsub]
      exact (d.quad _).trans (mul_le_mul_of_nonneg_left hmove (sq_nonneg _))
    have h3 : (T:ℝ)*mixLoss Q l a ≤ v^2 := hmix
    have h4 : (T:ℝ)*Ridge.inner (P Q) a a ≤ h^2 := d.var i
    refine (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg T : 0 ≤ (T:ℝ))).trans ?_
    unfold scoreEnergy
    rw [mul_left_comm (T:ℝ),mul_add (T:ℝ),mul_left_comm (T:ℝ) (1+u),
      mul_left_comm (T:ℝ) ((1+1/u)*Real.exp ε),mul_add (T:ℝ),mul_left_comm (T:ℝ) (Real.exp ε)]
    gcongr
  change walshGap (g.tilt 1 _) (f.report Q 1 _) I = _
  rw [diff_image]
  simp only [walshGap_eq_moment_sub,MaskLaw.moment,← Finset.sum_sub_distrib,coeff,Ridge.inner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [LinearRow.tilt,law,he,hbase,hz,report_eq,hs,w]
  ring

lemma rescaled {r x : ℝ} (ht : 0 < T) (hx : 0 ≤ x) (hb : (n:ℝ)/T ≤ C)
    (hr : 1 ≤ r) (hg : ((n:ℝ)*T)*x ≤ R) :
    (n:ℝ)^2*(1/r)^2*x ≤ C*R := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have h1 : (1/r)^2 ≤ 1 := by
    have hp : 0 < r := by linarith
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ 1/r) (div_le_self zero_le_one hr) 2
  refine le_trans ?_ (mul_le_mul hb hg (by positivity) ((by positivity : 0 ≤ (n:ℝ)/T).trans hb))
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) h1) hx).trans_eq ?_
  field_simp

structure Ready (Q : Channel T) (n : ℕ) (ε β L h u v : ℝ) : Prop where
  cert : ∃ (A M : Mat T) (W : Scores T) (τ : ℝ)
    (J : Ridge.FilterMap (P Q) (diff Q A W) τ) (i : Fin T),
    MatrixBound A L ∧ Design Q A W M L L L h ∧
    1-v ≤ A i i ∧ (∀ y, Real.exp ε * |W y i| ≤ u/2) ∧
    J.loss n (omegaN n β) M i ≤ v^2 ∧ (T:ℝ)*mix Q A W i ≤ v^2

structure Slack (ε β L h u v C G m δ : ℝ) : Prop where
  pos : 0 < v
  posU : 0 < u
  small : u ≤ 1/2
  beta : 0 < β
  stable : Real.exp ε * (L*v) ≤ u/2
  mean : 0 < 1-v-L*v
  signal : 1-δ ≤ ((1-v-L*v)/(1+Real.sqrt (budgetD L)*v))^2
  info : C*scoreEnergy u (Real.exp ε) L h v ≤ (m+δ)^2
  close : Real.sqrt (C*(G*v^2))/2+v ≤ δ

def Accept (Q : Channel T) (n : ℕ) (β m δ : ℝ) :=
  ∃ (r : ℝ) (D : Model Q r), 1-δ ≤ 1*r^2 ∧ (n:ℝ)*D.g.energy ≤ (m+δ)^2 ∧ D.delta n β ≤ δ

end Balanced
end

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Comparison Filter Topology Spectral High
namespace Balanced
variable {T n : ℕ} {Q : Channel T} {ε γ K h B L R ω : ℝ} {μ : Fin T → ℝ}

open Spectral.Ridge.FilterMap
variable {C u v β G m δ : ℝ}

theorem realize (hp : PureLDP Q ε) (hc : Calibrated Q μ) (ht : 0 < T)
    (hl : 0 ≤ L) (hg : 1 ≤ G) (hG : (n:ℝ)*omegaN n β ≤ G) (hn : (n:ℝ)/T ≤ C)
    (htail : remainder n T β ≤ v) (s : Balanced.Slack ε β L h u v C G m δ)
    (a : Ready Q n ε β L h u v) : Balanced.Accept Q n β m δ := by
  obtain ⟨A,M,W,τ,J,i,ha,d,hii,hw,hcost,hmix⟩ := a.cert
  have hv := s.pos
  have hb := s.beta
  have ho : 0 ≤ omegaN n β := by unfold omegaN;positivity
  have hm := (Balanced.move_le J i ho).trans hcost
  let z := J.C (unit i)
  have hsig : 1-v-L*v ≤ act A z i := (show 1-v-L*v ≤ A i i-L*v by linarith only [hii]).trans
    (Balanced.steady d J i hv.le hl hm)
  have hfix := fix_bounds ha i z
  have hfix' : fixC A i z ≤ 1+Real.sqrt (budgetD L)*v := by
    have e := hfix.2.trans (mul_le_mul_of_nonneg_left hm (bD L))
    have g : (fixC A i z-1)^2 ≤ (Real.sqrt (budgetD L)*v)^2 := by
      rw [mul_pow,Real.sq_sqrt (bD L)];exact e
    linarith only [le_of_sq_le_sq g (by positivity)]
  have hw' (y : Row T) : Real.exp ε * |Ridge.image W z y| ≤ u := by
    have h2 : |Ridge.image W (unit i-z) y| ≤ L*v := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow]
      have cs : (Ridge.image W (unit i-z) y)^2 ≤ norm2 (W y)*norm2 (unit i-z) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W y) (unit i-z)
      exact cs.trans (mul_le_mul (d.sup y) hm (nn_norm _) (sq_nonneg _))
    unfold z
    rw [Balanced.Jimage J W i y]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos ε).le).trans ?_
    rw [mul_add]
    exact (add_le_add (hw y) ((mul_le_mul_of_nonneg_left h2
      (Real.exp_pos ε).le).trans s.stable)).trans_eq (add_halves u)
  obtain ⟨D,hE,hgap⟩ := model hp d ha s.posU s.small i z (s.mean.trans_le hsig) hw' hm hmix
  refine ⟨_,D,?_,?_,?_⟩
  · rw [one_mul]
    have h0 := s.mean
    have hc' := zero_lt_one.trans_le hfix.1
    refine s.signal.trans (pow_le_pow_left₀ (div_nonneg h0.le (hc'.le.trans hfix')) ?_ 2)
    exact (div_le_div_of_nonneg_left h0.le hc' hfix').trans
      (div_le_div_of_nonneg_right hsig hc'.le)
  · have hnn : 0 ≤ D.g.energy := add_nonneg (D.g.moment_nonneg 2)
      (mul_nonneg (by norm_num) (D.g.moment_nonneg 3))
    have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
    rw [show (n:ℝ)*D.g.energy = (n:ℝ)/T*((T:ℝ)*D.g.energy) by field_simp]
    exact (mul_le_mul hn hE (by positivity) ((by positivity : 0 ≤ (n:ℝ)/T).trans hn)).trans s.info
  · have g := (Balanced.level_bound d hc J ho hG hg i).trans
      (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hg))
    have he := rescaled ht
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)) hn hfix.1 g
    exact (delta_le D hb.le _ hgap he).trans ((add_le_add le_rfl htail).trans s.close)

#print axioms realize
end Balanced
end

