import Participation
open Finset Real
noncomputable section
namespace Roster.Depth
open Scan Draw Transfer
variable {T : ℕ} {σ : Domain}

/-- Only the response outside its own cell is prescribed. -/
def Test (X : ℕ → Vec T) (a b : ℕ) (h : ℝ) :=
  ∃ v : Vec T, energy v ≤ 1 ∧
    (∀ t < a, dot (X t) v = 0) ∧
    ∀ t, a+b ≤ t → t < T → dot (X t) v = h

def rows (B : Mat T) (t : ℕ) : Vec T := if h : t < T then B ⟨t,h⟩ else 0

def portion (L : Book σ T) (u : σ.U) (a b : ℕ) :=
  (L.hits u).filter fun i => a ≤ i.val ∧ i.val < a+b

theorem test_of_user (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (u : σ.U) (a b : ℕ) (fit : a+b ≤ T) :
    Test (rows B) a b ((portion L u a b).card : ℝ) := by
  let z := fun t : Fin T => if a ≤ t.val ∧ t.val < a+b then (1:ℝ) else 0
  obtain ⟨v,q,e⟩ := pull B (h.2.2 u z (by intro i; unfold z; split <;> norm_num))
  have eq (t : ℕ) (ht : t < T) : dot (rows B t) v =
      ∑ i ∈ portion L u a b, (if i.val ≤ t then (1:ℝ) else 0) := by
    simp only [rows,ht,↓reduceDIte,portion,sum_filter]
    have p := congrFun q ⟨t,ht⟩
    simpa only [applyM,z,ite_mul,one_mul,zero_mul,Fin.le_def] using p
  refine ⟨v,e,?_,?_⟩
  · intro t ht
    rw [eq t (by omega)]
    apply sum_eq_zero
    intro i hi
    have := (mem_filter.mp hi).2
    simp [show ¬ i.val ≤ t by omega]
  · intro t l ht
    rw [eq t ht]
    have all : ∀ i ∈ portion L u a b, (if i.val ≤ t then (1:ℝ) else 0) = 1 := by
      intro i hi
      have := (mem_filter.mp hi).2
      simp [show i.val ≤ t by omega]
    rw [sum_congr rfl all]
    simp

theorem tiles (a b n : ℕ) (f : ℕ → ℝ) :
    win a (n*b) f = ∑ r ∈ range b, win 0 n (fun i => f (a+i*b+r)) := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [Nat.succ_mul,cut,ih]
    simp only [win,sum_range_succ,zero_add,sum_add_distrib]

theorem line {a b p : ℕ} (X : ℕ → Vec T) (h : ℕ → ℝ) (H : ℝ)
    (fit : a+4^p*b ≤ T)
    (bound : ∀ i < 4^p, (h i)^2 ≤ H^2)
    (test : ∀ i < 4^p, Test X (a+i*b) b (h i))
    (r : ℕ) (hr : r < b) :
    (p:ℝ)^2 * win 0 (4^p) (fun i => (h i)^2) ≤
      1024 * win 0 (4^p) (fun i => energy (X (a+i*b+r))) + 448*4^p*H^2 := by
  classical
  choose! v e lo hi using test
  let f : ℕ → Cell T := fun i => ⟨X (a+i*b+r),fun j => h i*v i j,(h i)^2⟩
  have stair : Stairs f 0 (4^p) (H^2) := by
    constructor
    · intro i _ u
      rw [zero_add] at u
      exact ⟨sq_nonneg _,bound i u⟩
    · intro i j _ ij uj
      rw [zero_add] at uj
      have l := Nat.mul_le_mul_right b ij
      have u := Nat.mul_le_mul_right b uj
      rw [Nat.succ_mul] at l u
      have left := lo j uj (a+i*b+r) (by omega)
      have right := hi i (ij.trans uj) (a+j*b+r) (by omega) (by omega)
      have scale (x y : Vec T) (k : ℝ) :
          dot x (fun t => k*y t) = k*dot x y := by
        simp only [dot,mul_sum,mul_left_comm]
      simp only [f,scale,left,right,mul_zero,pow_two,and_self]
  apply depth_bound stair (sq_nonneg H)
  intro i _ u
  rw [zero_add] at u
  simp only [f,energy,mul_pow,← mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (e i u)

theorem grid_depth {a b p : ℕ} (X : ℕ → Vec T) (h : ℕ → ℝ) (H : ℝ)
    (fit : a+4^p*b ≤ T)
    (bound : ∀ i < 4^p, (h i)^2 ≤ H^2)
    (test : ∀ i < 4^p, Test X (a+i*b) b (h i)) :
    (p:ℝ)^2 * (b * win 0 (4^p) (fun i => (h i)^2)) ≤
      1024 * win a (4^p*b) (fun i => energy (X i)) + 448*(4^p*b:ℕ)*H^2 := by
  have u := sum_le_sum (s:=range b) (fun r hr => line X h H fit bound test r (mem_range.mp hr))
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at u
  rw [← mul_sum] at u
  rw [tiles]
  push_cast
  linarith

/-- Maximum visits, computed on a completed interval. -/
def peak (L : Book σ T) (a b : ℕ) : ℕ := by
  classical
  exact univ.sup (fun u => (portion L u a b).card)

theorem peak_le (L : Book σ T) {a b i j : ℕ} (l : a ≤ i) (r : i+j ≤ a+b) :
    peak L i j ≤ peak L a b := by
  classical
  unfold peak
  apply Finset.sup_le_iff.mpr
  intro u hu
  apply le_trans _ (Finset.le_sup (f:=fun v => (portion L v a b).card) hu)
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h1,by omega⟩

theorem peak_test (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (a b : ℕ) (fit : a+b ≤ T) :
    Test (rows B) a b (peak L a b) := by
  classical
  have ne : (univ : Finset (σ.U)).Nonempty := ⟨(L.active ⟨0,ht⟩).choose,mem_univ _⟩
  obtain ⟨u,_,e⟩ := exists_mem_eq_sup _ ne (fun u => (portion L u a b).card)
  unfold peak
  rw [e]
  exact test_of_user L B h _ _ _ fit

theorem after {X : ℕ → Vec T} {a n : ℕ} {H : ℝ} (test : Test X a n H)
    (t : ℕ) (l : a+n ≤ t) (u : t < T) : H^2 ≤ energy (X t) := by
  obtain ⟨v,ev,_,eq⟩ := test
  rw [←eq t l u]
  exact (sum_mul_sq_le_sq_mul_sq univ (X t) v).trans
    (mul_le_of_le_one_right (enn _) ev)

theorem user_depth (L : Book σ T) (B : Mat T) (h : Tested L (cov B))
    (ht : 0 < T) (a b p : ℕ) (fit : a+4^p*b ≤ T) :
    (p:ℝ)^2 * (b * win 0 (4^p) (fun i => (↑(peak L (a+i*b) b):ℝ)^2)) ≤
      1024 * win a (4^p*b) (fun i => energy (rows B i)) +
      448*(4^p*b:ℕ)*(↑(peak L a (4^p*b)):ℝ)^2 := by
  apply grid_depth (rows B) (fun i => (peak L (a+i*b) b:ℝ))
  · exact fit
  · intro i hi
    have l := Nat.mul_le_mul_right b hi
    rw [Nat.succ_mul] at l
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast peak_le L (by omega : a ≤ a+i*b) (by omega : a+i*b+b ≤ a+4^p*b)) _
  · intro i hi
    have l := Nat.mul_le_mul_right b hi
    rw [Nat.succ_mul] at l
    exact peak_test L B h ht _ _ (by omega)

#print axioms test_of_user
#print axioms grid_depth
#print axioms user_depth
end Roster.Depth
