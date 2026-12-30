import Bases
import Algebra

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Paper
namespace Sprint

variable {T : ℕ}

def neg (y : Row T) : Row T := fun i => !(y i)
@[simp] theorem neg_s (y : Row T) (i : Fin T) : sign (neg y i) = -sign (y i) := by
  unfold neg; cases y i <;> norm_num [sign]

def rev (T : ℕ) : Row T ≃ Row T :=
  (show Function.Involutive (@neg T) by intro y; funext i; simp [neg]).toPerm _

lemma sum_neg (f : Row T → ℝ) : ∑ y, f (neg y) = ∑ y, f y := (rev T).sum_comp f

theorem cardPos (T : ℕ) : 0 < (Fintype.card (Row T) : ℝ) := by
  exact_mod_cast Fintype.card_pos

@[simp] theorem absS (z : Bool) : |sign z| = 1 := by cases z <;> simp [sign]

theorem sign0 (j : Fin T) : ∑ y : Row T, sign (y j) = 0 := by
  have h := walshChar_orthogonal {j} ∅
  simpa using h

theorem sign2 (j k : Fin T) :
    ∑ y : Row T, sign (y j)*sign (y k) =
      if j=k then (Fintype.card (Row T) : ℝ) else 0 := by
  simpa using walshChar_orthogonal {j} {k}

def avg (x : Row T) := (∑ i, sign (x i)) / T

lemma avg_le (ht : 0 < T) (x : Row T) : |avg x| ≤ 1 := by
  have h : 0 < (T : ℝ) := by exact_mod_cast ht
  rw [avg, abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp)

lemma dot_le (x y : Row T) : |dot x y| ≤ T := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

def atom (z y : Row T) : ℝ := (if y=z then 1 else 0) + (if y=neg z then 1 else 0)
def delta (F : Frame T) (x : Row T) (i : Fin T) (s : ℝ) :=
  (19 * s * sign (x i) + F.tau i * avg x) / 20

def wt (F : Frame T) (a : ℝ) (x y : Row T) : ℝ :=
  (49 / (200*T)) * (∑ i,
      ((1 + a * delta F x i 1) * atom (F.u i) y +
       (1 + a * delta F x i (-1)) * atom (F.v i) y)) +
  (1 + a * (dot x y / T)) / (50 * Fintype.card (Row T))

lemma orient (F : Frame T) (a : ℝ) (x : Row T) (f : Row T → ℝ) :
    ∑ y, wt F a x y * f y =
    49 / (200*T) * (∑ i, ((1 + a * delta F x i 1) * (f (F.u i) + f (neg (F.u i))) +
       (1 + a * delta F x i (-1)) * (f (F.v i) + f (neg (F.v i))))) +
    ((∑ y, f y) + a/T * (∑ y, dot x y * f y)) / (50 * Fintype.card (Row T)) := by
  have pair (z : Row T) : ∑ y, atom z y * f y = f z + f (neg z) := by
    simp [atom, add_mul, ite_mul, Finset.sum_add_distrib]
  have sc (c : ℝ) (z : Row T) : ∑ y, c * atom z y * f y =
      c * (f z + f (neg z)) := by simp only [mul_assoc, ← Finset.mul_sum, pair]
  unfold wt
  simp only [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_assoc (49 / (200*(T:ℝ))), Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [add_mul]
    simp only [Finset.sum_add_distrib, sc]
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    ring

lemma dot_mean (x : Row T) : ∑ y, dot x y = 0 := by
  unfold dot
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sign0]

lemma dot_s (x : Row T) (j : Fin T) :
    ∑ y, dot x y * sign (y j) = Fintype.card (Row T) * sign (x j) := by
  simp only [dot, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sign2, mul_comm]

lemma mass (F : Frame T) (a : ℝ) (ht : 0 < T) (x : Row T) :
    ∑ y, wt F a x y = 1 := by
  have h : 0 < (T : ℝ) := by exact_mod_cast ht
  have hc := cardPos T
  have lump (i : Fin T) :
      (1 + a * delta F x i 1) * (1+1) + (1 + a * delta F x i (-1)) * (1+1) =
      4 + a * avg x / 5 * F.tau i := by unfold delta; ring
  simpa only [mul_one, lump, Finset.sum_add_distrib, ← Finset.mul_sum, F.balance,
    dot_mean, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
    (orient F a x (fun _ => 1)).trans (by
      simp only [mul_one, lump, Finset.sum_add_distrib, ← Finset.mul_sum, F.balance,
        dot_mean, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      field_simp
      ring)

lemma delta_le (F : Frame T) (ht : 0 < T) (x : Row T) (i : Fin T) (s : ℝ) (hs : |s| = 1) :
    |delta F x i s| ≤ 1 := by
  have htau : |F.tau i| = 1 := by
    have hh := F.unit i
    nlinarith [sq_abs (F.tau i), abs_nonneg (F.tau i)]
  unfold delta
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<20), div_le_iff₀ (by norm_num : (0:ℝ)<20)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hs, absS, abs_mul, htau, abs_of_pos (by norm_num : (0:ℝ)<19)]
  linarith [avg_le ht x]

lemma base_floor (F : Frame T) (x y : Row T) :
    1/(50*(Fintype.card (Row T):ℝ)) ≤ wt F 0 x y := by
  simp only [wt, zero_mul, add_zero, one_mul, atom]
  exact le_add_of_nonneg_left (by positivity)

lemma wt_pos (F : Frame T) (ht : 0 < T) (x y : Row T) {a : ℝ} (ha : |a| ≤ 1) :
    0 ≤ wt F a x y := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have ok {r : ℝ} (he : |r| ≤ 1) : 0 ≤ 1 + a*r := by
    have g : |a*r| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ha (abs_nonneg r)).trans (by simpa using he)
    linarith [(abs_le.mp g).1]
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
    · exact mul_nonneg (ok (delta_le F ht x i 1 (by norm_num))) (by unfold atom; positivity)
    · exact mul_nonneg (ok (delta_le F ht x i (-1) (by norm_num))) (by unfold atom; positivity)
  · apply div_nonneg (ok ?_) (by positivity)
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
    exact dot_le _ _

lemma affine (F : Frame T) (a b : ℝ) (x z y : Row T) :
    wt F (a*b) x y = (1-a)*wt F 0 z y + a*wt F b x y := by
  simp only [wt, zero_mul, add_zero, one_mul]
  have h : (∑ i, ((1+a*b*delta F x i 1)*atom (F.u i) y +
          (1+a*b*delta F x i (-1))*atom (F.v i) y)) =
      (1-a)*(∑ i, (atom (F.u i) y + atom (F.v i) y)) +
      a*(∑ i, ((1+b*delta F x i 1)*atom (F.u i) y +
          (1+b*delta F x i (-1))*atom (F.v i) y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]; ring

structure Budget where
  a : ℝ
  pos : 0 < a
  small : a ≤ 1/5

def Budget.eps (p : Budget) := Real.log ((1+p.a)/(1-p.a))

def channel (F : Frame T) (p : Budget) (ht : 0 < T) : Channel T where
  weight := wt F p.a
  nonneg := fun x y => wt_pos F ht x y (by rw [abs_of_pos p.pos]; linarith [p.small])
  mass := mass F p.a ht

variable (F : Frame T) (p : Budget) (ht : 0 < T)
include ht in
theorem privacy : PureLDP (channel F p ht) p.eps := by
  intro x z y
  have hp := p.pos
  have h1 : 0 < 1-p.a := by linarith [p.small]
  have l := affine F p.a 1 z z y
  have u := affine F (-p.a) (-1) x z y
  rw [mul_one] at l
  rw [neg_mul_neg, mul_one] at u
  have hl : (1-p.a)*wt F 0 z y ≤ wt F p.a z y := by
    rw [l]; exact le_add_of_nonneg_right (mul_nonneg hp.le (wt_pos F ht _ _ (by norm_num)))
  have hu : wt F p.a x y ≤ (1+p.a)*wt F 0 z y := by
    rw [u, sub_neg_eq_add]; exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (wt_pos F ht _ _ (by norm_num)))
  change wt F p.a x y ≤ Real.exp p.eps * wt F p.a z y
  rw [Budget.eps, Real.exp_log (by positivity)]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+p.a)/(1-p.a))))
  field_simp
  exact le_rfl

theorem calibrated : Calibrated (channel F p ht) (fun _ => p.a/(50*T)) := by
  intro t
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have hc := cardPos T
  have hp := p.pos
  refine ⟨by positivity, fun x => ?_⟩
  change ∑ y, wt F p.a x y * sign (y t) = _
  rw [orient F p.a x (fun y => sign (y t))]
  simp only [neg_s, add_neg_cancel, mul_zero, add_zero, Finset.sum_const_zero, zero_add,
    sign0, dot_s]
  field_simp

#print axioms privacy
#print axioms calibrated
end Sprint
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

lemma flip_wt (a : ℝ) (x y : Row T) : wt F a (neg x) y = wt F (-a) x y := by
  have h : avg (neg x) = -avg x := by simp [avg, Finset.sum_neg_distrib, neg_div]
  have g : dot (neg x) y = -dot x y := by simp [dot, Finset.sum_neg_distrib]
  have d (i : Fin T) (s : ℝ) : delta F (neg x) i s = -delta F x i s := by
    unfold delta; rw [neg_s, h]; ring
  simp [wt, d, g, neg_div]

theorem average (y : Row T) :
    uniformAverage (channel F p ht) y = wt F 0 y y := by
  have hc := cardPos T
  have pair (x : Row T) : wt F p.a x y + wt F p.a (neg x) y = 2 * wt F 0 y y := by
    rw [flip_wt]
    have g := affine F p.a 1 x y y
    have h := affine F (-p.a) 1 x y y
    rw [mul_one] at g h
    rw [g,h]; ring
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset (Row T))) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib,sum_neg (fun x => wt F p.a x y),Finset.sum_const,Finset.card_univ,
     nsmul_eq_mul] at e
  change (∑ x, wt F p.a x y) / _ = _
  rw [div_eq_iff hc.ne']
  linarith

theorem floorBound (y : Row T) :
    1/50 ≤ uniformOutputDensity (channel F p ht) y := by
  have hc := cardPos T
  rw [uniformOutputDensity, average]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_floor F y y) hc.le)
  field_simp
  exact le_rfl

lemma even_formula (a : ℝ) (x : Row T) (f : Row T → ℝ)
    (he : ∀ y, f (neg y) = f y) :
    (∑ y, wt F a x y * f y) =
    49 / (100*T) * (∑ i, ((1 + a * delta F x i 1) * f (F.u i) +
       (1 + a * delta F x i (-1)) * f (F.v i))) +
    (∑ y, f y) / (50 * Fintype.card (Row T)) := by
  have e := sum_neg (fun y => dot x y * f y)
  have d (y : Row T) : dot x (neg y) = - dot x y := by simp [dot, Finset.sum_neg_distrib]
  simp only [d, he, neg_mul, Finset.sum_neg_distrib] at e
  have h0 : ∑ y, dot x y * f y = 0 := by linarith
  rw [orient, h0, mul_zero, add_zero]
  simp only [he, mul_add, Finset.sum_add_distrib]
  ring

theorem isotropic (j k : Fin T) :
    (∑ y, uniformAverage (channel F p ht) y * (sign (y j) * sign (y k))) =
    if j=k then 1 else 0 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have hc := cardPos T
  let x : Row T := fun _ => true
  have av (y : Row T) : uniformAverage (channel F p ht) y = wt F 0 x y := by
    rw [average]; simp [wt]
  have h1 : (∑ i, sign (F.u i j) * sign (F.u i k)) = if j=k then (T:ℝ) else 0 := F.hut j k
  have h2 : (∑ i, sign (F.v i j) * sign (F.v i k)) = if j=k then (T:ℝ) else 0 := F.hvt j k
  simp_rw [av]
  rw [even_formula F 0 x (fun y => sign (y j)*sign (y k)) (by intro y; simp)]
  simp only [zero_mul,add_zero,one_mul,Finset.sum_add_distrib,h1,h2,sign2]
  split <;> field_simp <;> ring

#print axioms average
#print axioms floorBound
#print axioms isotropic
end Sprint

