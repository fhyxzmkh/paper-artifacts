import Scan
open Finset
noncomputable section
namespace Roster.Scan
open Transfer
variable {T : ℕ}

/- A self-contained finite substitute for the prefix nuclear-norm bound.
   The two contrasts use disjoint offsets, so diagonal entries are irrelevant. -/
def avg (a b c d : Vec T) : Vec T := fun j => (a j + b j + c j + d j)/4

theorem var_left (a b c d : Vec T) :
    4*energy (avg a b c d) + energy (fun t => a t - c t)/2 ≤
      energy a + energy b + energy c + energy d := by
  unfold energy
  simp only [avg,div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (b i-d i),sq_nonneg (a i+c i-b i-d i)]

theorem var_right (a b c d : Vec T) :
    4*energy (avg a b c d) + energy (fun t => b t - d t)/2 ≤
      energy a + energy b + energy c + energy d := by
  have h := var_left b a d c
  have e : avg b a d c = avg a b c d := by funext t; unfold avg; ring
  rw [e] at h
  linarith

theorem contrast {a c b d : Vec T}
    (ab : dot a b = 0) (ad : dot a d = 0) (cb : dot c b = 1) (cd : dot c d = 0)
    (z : ℝ) :
    z ≤ z^2*(energy (fun t => a t - c t)/2) + energy (fun t => b t - d t)/2 := by
  have e : ∑ t, (a t - c t)*(b t-d t) = -1 := by
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    unfold dot at *
    linarith
  have h : ∑ t, -2*z*((a t - c t)*(b t-d t)) ≤
      ∑ t, (z^2*(a t-c t)^2+(b t-d t)^2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z*(a i-c i)+(b i-d i))]
  rw [← mul_sum,e,sum_add_distrib,← mul_sum] at h
  unfold energy
  linarith

def coarse (X : ℕ → Vec T) (i : ℕ) :=
  avg (X (4*i)) (X (4*i+1)) (X (4*i+2)) (X (4*i+3))

theorem avg_dot (a b c d v : Vec T) :
    dot (avg a b c d) v = (dot a v + dot b v + dot c v + dot d v) / 4 := by
  unfold dot avg
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,div_eq_mul_inv, sum_mul]
  exact sum_congr rfl (fun i _ => by ring)

theorem dot_avg (v a b c d : Vec T) :
    dot v (avg a b c d) = (dot v a + dot v b + dot v c + dot v d) / 4 := by
  unfold dot avg
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl (fun i _ => by ring)

def Stair (n : ℕ) (X Y : ℕ → Vec T) : Prop :=
  ∀ i j, i < j → j < n → dot (X i) (Y j) = 0 ∧ dot (X j) (Y i) = 1

theorem reduced {n : ℕ} {X Y : ℕ → Vec T} (h : Stair (n*4) X Y) :
    Stair n (coarse X) (coarse Y) := by
  intro i j hij hj
  have f : ∀ r s, r < 4 → s < 4 →
    dot (X (4*i+r)) (Y (4*j+s)) = 0 ∧ dot (X (4*j+s)) (Y (4*i+r)) = 1 :=
    fun r s hr hs => h _ _ (by omega) (by omega)
  have t00 := f 0 0 (by decide) (by decide)
  have t01 := f 0 1 (by decide) (by decide)
  have t02 := f 0 2 (by decide) (by decide)
  have t03 := f 0 3 (by decide) (by decide)
  have t10 := f 1 0 (by decide) (by decide)
  have t11 := f 1 1 (by decide) (by decide)
  have t12 := f 1 2 (by decide) (by decide)
  have t13 := f 1 3 (by decide) (by decide)
  have t20 := f 2 0 (by decide) (by decide)
  have t21 := f 2 1 (by decide) (by decide)
  have t22 := f 2 2 (by decide) (by decide)
  have t23 := f 2 3 (by decide) (by decide)
  have t30 := f 3 0 (by decide) (by decide)
  have t31 := f 3 1 (by decide) (by decide)
  have t32 := f 3 2 (by decide) (by decide)
  have t33 := f 3 3 (by decide) (by decide)
  simp only [Nat.add_zero] at t00 t10 t20 t30 t01 t02 t03
  unfold coarse
  norm_num [avg_dot,dot_avg,t00,t01,t02,t03,t10,t11,t12,t13,t20,t21,t22,t23,t30,t31,t32,t33]

theorem four_sum (F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n*4), F j =
    ∑ i ∈ range n, (F (4*i) + F (4*i+1) + F (4*i+2) + F (4*i+3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp [show n*4 = 4*n by omega,sum_range_succ,add_assoc]

def mass (z : ℝ) (X Y : ℕ → Vec T) (i : ℕ) := z^2 * energy (X i) + energy (Y i)
theorem gains {n : ℕ} {X Y : ℕ → Vec T} (h : Stair (n*4) X Y) (z : ℝ)
    (i : ℕ) (hi : i < n) :
    4 * mass z (coarse X) (coarse Y) i + z ≤
      mass z X Y (4*i) + mass z X Y (4*i+1) + mass z X Y (4*i+2) + mass z X Y (4*i+3) := by
  have p := contrast (h (4*i) (4*i+1) (by omega) (by omega)).1
    (h (4*i) (4*i+3) (by omega) (by omega)).1
    (h (4*i+1) (4*i+2) (by omega) (by omega)).2
    (h (4*i+2) (4*i+3) (by omega) (by omega)).1 z
  have q := mul_le_mul_of_nonneg_left
    (var_left (X (4*i)) (X (4*i+1)) (X (4*i+2)) (X (4*i+3))) (sq_nonneg z)
  have r := var_right (Y (4*i)) (Y (4*i+1)) (Y (4*i+2)) (Y (4*i+3))
  unfold mass coarse
  linarith

theorem levels (p : ℕ) (X Y : ℕ → Vec T) (h : Stair (4^p) X Y) (z : ℝ) :
    (4:ℝ)^p*p*z ≤ 4 * ∑ i ∈ range (4^p), mass z X Y i := by
  induction p generalizing X Y with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (sq_nonneg _) (enn _)) (enn _))
  | succ p ih =>
    rw [pow_succ] at h
    have f := ih _ _ (reduced h)
    have g := sum_le_sum (s := range (4^p)) (fun i hi => gains h z i (mem_range.mp hi))
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at g
    push_cast at g
    rw [pow_succ (4:ℕ) p, four_sum, pow_succ (4:ℝ) p, Nat.cast_add,Nat.cast_one]
    linarith

theorem product_bound {M R C : ℝ} (hm : 0 < M) (hr : 0 ≤ R)
    (h : ∀ z : ℝ, M*z ≤ 4*(z^2*R+C)) : (M/8)^2 ≤ R*C := by
  have hx : 0 < R := by
    rcases hr.eq_or_lt with e|e
    · have q := h ((4*C+1)/M)
      rw [← e, mul_zero, zero_add, mul_div_cancel₀ _ hm.ne'] at q
      linarith
    · exact e
  have q := h (M/(8*R))
  field_simp at q
  linarith

def extend {n : ℕ} (X : Fin n → Vec T) (i : ℕ) : Vec T :=
  if h : i < n then X ⟨i,h⟩ else fun _ => 0

theorem prefix_product {m p : ℕ} (hp : 0 < p) (fit : 4^p ≤ m) :
    PrefixLB T m (((4:ℝ)^p*p/8)^2) := by
  intro X Y h
  have st : Stair (4^p) (extend X) (extend Y) := by
    intro i j hij hj
    have aj := hj.trans_le fit
    have ai := hij.trans aj
    simp only [extend,ai,aj,↓reduceDIte,h,Fin.le_def]
    simp [hij.le,not_le.mpr hij]
  have small (U : Fin m → Vec T) :
      ∑ i ∈ range (4^p), energy (extend U i) ≤ ∑ i, energy (U i) := by
    rw [sum_fin_eq_sum_range]
    apply le_trans (b := ∑ i ∈ range m, energy (extend U i))
    · exact sum_le_sum_of_subset_of_nonneg (range_mono fit) (fun _ _ _ => enn _)
    · refine sum_le_sum fun i hi => ?_
      simp [extend, mem_range.mp hi]
  apply product_bound (by positivity) (sum_nonneg fun _ _ => enn _)
  intro z
  have q := levels p _ _ st z
  simp only [mass,sum_add_distrib,← mul_sum] at q
  exact q.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (small X) (sq_nonneg _)) (small Y)) (by norm_num))

/-- A numerical logarithm is not needed. q is the number of full levels. -/
theorem scan_scale {m p : ℕ} (hp : 0 < p) (fit : 4^p ≤ m) (full : m < 4^(p+1)) :
    PrefixLB T m ((((m:ℝ)+1)*p/32)^2) := by
  have r : (m:ℝ)+1 ≤ 4^p * (4:ℝ) := by
    rw [← pow_succ]
    exact_mod_cast Nat.succ_le_of_lt full
  intro X Y h
  apply le_trans _ (prefix_product hp fit X Y h)
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) p)]

#print axioms gains
#print axioms levels
#print axioms prefix_product
#print axioms scan_scale
end Roster.Scan
