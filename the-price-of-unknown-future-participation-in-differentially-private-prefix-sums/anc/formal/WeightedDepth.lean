import LongHorizon
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Transfer
variable {T : ℕ}

/-- A cell records the mean output row, the mean scaled response and
the mean of the squared visit counts. -/
structure Cell (T : ℕ) where
  x : Vec T
  y : Vec T
  s : ℝ

def combine (a b c d : Cell T) : Cell T :=
  ⟨avg a.x b.x c.x d.x, avg a.y b.y c.y d.y, (a.s+b.s+c.s+d.s)/4⟩

def gap (a b c d : Cell T) : Prop :=
  dot a.x b.y = 0 ∧ dot a.x d.y = 0 ∧ dot c.x b.y = b.s ∧ dot c.x d.y = 0

def cost (z : ℝ) (a : Cell T) := z^2*energy a.x + energy a.y

theorem earn (z : ℝ) {a b c d : Cell T} (q : gap a b c d) :
    4*cost z (combine a b c d) + z*b.s ≤ cost z a + cost z b + cost z c + cost z d := by
  obtain ⟨ab,ad,cb,cd⟩ := q
  have e : ∑ t, (a.x t - c.x t)*(b.y t-d.y t) = -b.s := by
    simp only [sub_mul,mul_sub,sum_sub_distrib]
    unfold dot at *
    linarith
  have h : ∑ t, -2*z*((a.x t - c.x t)*(b.y t-d.y t)) ≤
      ∑ t, (z^2*(a.x t-c.x t)^2+(b.y t-d.y t)^2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z*(a.x i-c.x i)+(b.y i-d.y i))]
  rw [← mul_sum,e,sum_add_distrib,← mul_sum] at h
  have l := mul_le_mul_of_nonneg_left (var_left a.x b.x c.x d.x) (sq_nonneg z)
  have r := var_right a.y b.y c.y d.y
  simp only [cost,combine,energy] at l r ⊢
  linarith

theorem decay (p : ℕ) : (p:ℝ) * ((7/8)^p * exp (p/16)) ≤ 14 := by
  have a := Real.add_one_le_exp (-(1/16))
  rw [Real.exp_neg] at a
  have b : exp (1/16) ≤ 16/15 := by
    have := (le_inv_comm₀ (by norm_num : (0:ℝ)< -(1/16)+1) (exp_pos _)).mp a
    norm_num at this
    linarith
  have aux : ((p:ℝ)+14) * ((7/8)^p * exp (p/16)) ≤ 14 := by
    induction p with
    | zero => norm_num
    | succ p ih =>
      rw [Nat.cast_succ,add_div,Real.exp_add,pow_succ]
      have u : ((p:ℝ)+1+14)*((7/8)*exp (1/16)) ≤ p+14 := by
        nlinarith [show (0:ℝ) ≤ p by positivity]
      apply le_trans _ ih
      convert mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ (7/8)^p * exp (p/16) by positivity) using 1
      ring
  apply le_trans _ aux
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def win (o n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, f (o+i)

theorem cut (o n m : ℕ) (f : ℕ → ℝ) :
    win o (n+m) f = win o n f + win (o+n) m f := by
  simp only [win,sum_range_add,add_assoc]

theorem quarters (o n : ℕ) (f : ℕ → ℝ) :
    win o (n*4) f = win o n f + win (o+n) n f +
      win (o+n+n) n f + win (o+n+n+n) n f := by
  rw [show n*4=n+n+n+n by omega,cut,cut,cut]
  simp only [add_assoc]

def mean (f : ℕ → Cell T) : ℕ → ℕ → Cell T
  | 0, o => f o
  | p+1, o =>
    let n := 4^p
    combine (mean f p o) (mean f p (o+n)) (mean f p (o+n+n)) (mean f p (o+n+n+n))

theorem mean_x (f : ℕ → Cell T) (o p : ℕ) (v : Vec T) (b : ℝ)
    (h : ∀ i, o ≤ i → i < o+4^p → dot (f i).x v = b) :
    dot (mean f p o).x v = b := by
  induction p generalizing o with
  | zero => exact h _ le_rfl (by simp)
  | succ p ih =>
    rw [pow_succ] at h
    have hp : (0:ℕ) < 4^p := by positivity
    have a := fun j (l : o ≤ j) (u : j+4^p ≤ o+4^p*4) =>
      ih j (fun i hi ui => h i (by omega) (by omega))
    simp only [mean,combine,avg_dot]
    rw [a o (by omega) (by omega),a (o+4^p) (by omega) (by omega),
      a (o+4^p+4^p) (by omega) (by omega),a (o+4^p+4^p+4^p) (by omega) (by omega)]
    ring

theorem mean_y (f : ℕ → Cell T) (o p : ℕ) (v : Vec T) (b : ℝ)
    (h : ∀ i, o ≤ i → i < o+4^p → dot v (f i).y = b*(f i).s) :
    dot v (mean f p o).y = b*(mean f p o).s := by
  induction p generalizing o with
  | zero => exact h _ le_rfl (by simp)
  | succ p ih =>
    rw [pow_succ] at h
    have hp : (0:ℕ) < 4^p := by positivity
    have a := fun j (l : o ≤ j) (u : j+4^p ≤ o+4^p*4) =>
      ih j (fun i hi ui => h i (by omega) (by omega))
    simp only [mean,combine,dot_avg]
    rw [a o (by omega) (by omega),a (o+4^p) (by omega) (by omega),
      a (o+4^p+4^p) (by omega) (by omega),a (o+4^p+4^p+4^p) (by omega) (by omega)]
    ring

structure Stairs (f : ℕ → Cell T) (o n : ℕ) (H : ℝ) : Prop where
  lim : ∀ i, o ≤ i → i < o+n → 0 ≤ (f i).s ∧ (f i).s ≤ H
  pair : ∀ i j, o ≤ i → i < j → j < o+n →
    dot (f i).x (f j).y = 0 ∧ dot (f j).x (f i).y = (f i).s

theorem across {o n p : ℕ} {f : ℕ → Cell T} {H : ℝ} (h : Stairs f o n H)
    (a b : ℕ) (l : o ≤ a) (e : a+4^p ≤ b) (u : b+4^p ≤ o+n) :
    dot (mean f p a).x (mean f p b).y = 0 ∧
    dot (mean f p b).x (mean f p a).y = (mean f p a).s := by
  constructor
  · rw [← zero_mul (mean f p b).s]
    apply mean_y
    intro j hj uj
    rw [zero_mul]
    exact mean_x _ _ _ _ _ fun i hi ui => (h.pair i j (by omega) (by omega) (by omega)).1
  · conv => rhs; rw [← one_mul (mean f p a).s]
    apply mean_y
    intro i hi ui
    rw [one_mul]
    exact mean_x _ _ _ _ _ fun j hj uj => (h.pair i j (by omega) (by omega) (by omega)).2

theorem weight (f : ℕ → Cell T) (o p : ℕ) :
    (4:ℝ)^p * (mean f p o).s = win o (4^p) (fun i => (f i).s) := by
  induction p generalizing o with
  | zero => simp [mean,win]
  | succ p ih =>
    rw [pow_succ (4:ℕ), quarters,← ih,← ih,← ih,← ih,pow_succ]
    simp only [mean,combine]
    ring

/-- Subtract one unit of the potential on the second quarter. Its
    contrast pays for this subtraction, leaving geometric decay. -/
theorem potential {o p : ℕ} {f : ℕ → Cell T} {H z : ℝ}
    (h : Stairs f o (4^p) H) (hz : 0 ≤ z) (hH : 0 ≤ H) (t : ℝ) :
    (4:ℝ)^p * (cost z (mean f p o) + t*z*(mean f p o).s) ≤
      win o (4^p) (fun i => cost z (f i)) + z*H*(7/2)^p * exp t := by
  induction p generalizing o t with
  | zero =>
    obtain ⟨l,u⟩ := h.lim o le_rfl (by simp)
    have e := mul_le_mul_of_nonneg_right
      (le_trans (by linarith : t ≤ t+1) (add_one_le_exp t)) (mul_nonneg hz l)
    simp only [mean,pow_zero,win,range_one,sum_singleton,add_zero,mul_one,one_mul]
    linarith [mul_le_mul_of_nonneg_left u (mul_nonneg hz (exp_pos t).le)]
  | succ p ih =>
    rw [pow_succ (4:ℕ)] at h ⊢
    have hp : (0:ℕ) < 4^p := by positivity
    let n : ℕ := 4^p
    have hn : 0 < n := hp
    let a := mean f p o
    let b := mean f p (o+n)
    let c := mean f p (o+n+n)
    let d := mean f p (o+n+n+n)
    have g : gap a b c d :=
      ⟨(across (p:=p) h o (o+n) le_rfl le_rfl (by unfold n; omega)).1,
       (across (p:=p) h o (o+n+n+n) le_rfl (by unfold n; omega) (by unfold n; omega)).1,
       (across (p:=p) h (o+n) (o+n+n) (by omega) le_rfl (by unfold n; omega)).2,
       (across (p:=p) h (o+n+n) (o+n+n+n) (by omega) le_rfl (by unfold n; omega)).1⟩
    have recu (j : ℕ) (l : o ≤ j) (u : j+n ≤ o+n*4) (s : ℝ) :=
      ih (o:=j) ⟨fun i li ui => h.lim i (by omega) (by unfold n at *; omega),
        fun i k li e uk => h.pair i k (by omega) e (by unfold n at *; omega)⟩ s
    have q0 := recu o le_rfl (by omega) t
    have q1 := recu (o+n) (by omega) (by omega) (t-1)
    have q2 := recu (o+n+n) (by omega) (by omega) t
    have q3 := recu (o+n+n+n) (by omega) (by omega) t
    have aux : exp (t-1) ≤ exp t/2 := by
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
        (by linarith [add_one_le_exp 1])
    have er := mul_le_mul_of_nonneg_left aux
      (show 0 ≤ z*H*(7/2)^p by positivity)
    have pay := mul_le_mul_of_nonneg_left (earn z g) (show (0:ℝ) ≤ 4^p by positivity)
    rw [quarters,pow_succ (4:ℝ),pow_succ (7/2:ℝ)]
    change (4:ℝ)^p*4 * (cost z (combine a b c d) + t*z*((a.s+b.s+c.s+d.s)/4)) ≤ _
    unfold a b c d at *
    unfold n at *
    linarith only [q0,q1,q2,q3,er,pay]

/-- A deterministic weighted depth bound. The rows and responses can
    have arbitrary dimension. Diagonal pairings are unconstrained. -/
theorem depth_bound {o p : ℕ} {f : ℕ → Cell T} {H : ℝ}
    (h : Stairs f o (4^p) H) (hH : 0 ≤ H)
    (col : ∀ i, o ≤ i → i < o+4^p → energy (f i).y ≤ (f i).s) :
    (p:ℝ)^2 * win o (4^p) (fun i => (f i).s) ≤
      1024 * win o (4^p) (fun i => energy (f i).x) + 448 * 4^p * H := by
  have ne : 0 ≤ win o (4^p) (fun i => energy (f i).x) := sum_nonneg fun i _ => enn _
  by_cases e : p = 0
  · rw [e] at ne ⊢
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hp : (0:ℝ)<p := by positivity
  let z := (32:ℝ)/p
  have hz : 0 < z := by unfold z; positivity
  have v := potential h hz.le hH (p/16)
  have u : win o (4^p) (fun i => cost z (f i)) ≤
      z^2*win o (4^p) (fun i => energy (f i).x) + win o (4^p) (fun i => (f i).s) := by
    simp only [cost,win,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    exact add_le_add le_rfl (col _ (by omega) (Nat.add_lt_add_left (mem_range.mp hi) _))
  have nn : 0 ≤ (4:ℝ)^p * cost z (mean f p o) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _) (enn _)) (enn _))
  have eq : (p:ℝ)/16*z = 2 := by unfold z; field_simp; ring
  rw [eq,mul_add,mul_left_comm _ (2:ℝ),weight] at v
  have a : win o (4^p) (fun i => (f i).s) ≤
      z^2*win o (4^p) (fun i => energy (f i).x) + z*H*(7/2)^p * exp (p/16) := by linarith
  have b := mul_le_mul_of_nonneg_left (decay p)
    (show 0 ≤ 32*(4:ℝ)^p*H by positivity)
  have b' : (4:ℝ)^p * (7/8)^p = (7/2)^p := by rw [← mul_pow]; norm_num
  have aux : 32*(p:ℝ)*H*(7/2)^p*exp (p/16) ≤ 448 * 4^p * H := by
    rw [← b']
    linarith only [b]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
  unfold z
  rw [mul_add,← mul_assoc,← mul_pow, mul_div_cancel₀ _ hp.ne']
  norm_num
  convert aux using 1
  field_simp

#print axioms potential
#print axioms depth_bound
end Roster.Depth
