import LevelDraw
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2000000
variable {k : ℕ}

def below (j : ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i::is => (if i.val < j then 1 else 0) + below j is

def ties (j : ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i::is => (if i.val = j then 1 else 0) + ties j is

theorem below_step (is : List (Fin k)) (j : ℕ) :
    below (j+1) is = below j is + ties j is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [below,below,ties,ih]
    split_ifs <;> omega

theorem below_ends (is : List (Fin k)) :
    below 0 is = 0 ∧ below k is = is.length := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih => simp [below,ih.1,ih.2,add_comm]

def listWindow {K : ℝ} (is : List (Fin k)) (hk : 4 ≤ (k:ℝ)) (hK : (k:ℝ) ≤ K)
    (A : ℝ) : Ordinary K := by
  let xs := is.map cellDirection
  have hd : ∀ z ∈ xs, |z| ≤ 1/2 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact direction_range _
  exact {
    k := k
    hk := hk
    hK := hK
    xs := xs
    dir := hd
    z := xs.sum / xs.length
    mean := (mean_range xs hd).2
    hz := (mean_range xs hd).1
    cells := {
      c := fun j => below j is
      mono := monotone_nat_of_le_succ (fun j => by rw [below_step]; omega)
      start := (below_ends is).1
      finish := by simp [xs,(below_ends is).2]
      hk := by exact_mod_cast (show (0:ℝ)<k by linarith) }
    sparse := decide ((is.length:ℝ) < A*Real.sqrt k) }

def adjacentLevels (j : ℕ) (q : ℝ) (r : ℕ) := (1-q)*hit j r + q*hit (j+1) r

theorem two_levels (j : ℕ) (hj : j < k) (q : ℝ) (f : ℕ → ℝ) :
    (∑ r ∈ range (k+1), adjacentLevels j q r * f r) = (1-q)*f j + q*f (j+1) := by
  unfold adjacentLevels hit
  simp only [add_mul,sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp [mem_range.mpr (by omega : j < k+1),mem_range.mpr (by omega : j+1 < k+1)]

theorem adjacent_draw (j : ℕ) (hj : j < k) (q : ℝ) (is : List (Fin k)) (h : ℕ → ℝ) :
    levelDraw (adjacentLevels j q) is h =
    bern q (ties j is) (fun i => h (below j is+i)) := by
  induction is generalizing h with
  | nil => simp [levelDraw,ties,below,bern]
  | cons i is ih =>
    rw [levelDraw,two_levels _ hj,ih,ih,ties,below]
    rcases lt_trichotomy i.val j with h1|h1|h1
    · simp only [h1,show i.val < j+1 by omega,h1.ne,ite_true,ite_false,zero_add,
        show ∀ n : ℕ, 1+below j is+n = below j is+n+1 from fun n => by omega]
      ring
    · simp only [h1,lt_irrefl,lt_add_one,ite_true,ite_false,zero_add,add_comm 1,bern,
        ← Nat.add_assoc]
      ring
    · simp only [not_lt.mpr h1.le,not_lt.mpr (show j+1 ≤ i.val from h1),
        h1.ne',ite_false,zero_add]
      ring

theorem average_bern (m : ℕ) (h : ℕ → ℝ) :
    (∫ q in (0:ℝ)..1, bern q m h) =
      ∑ i ∈ range (m+1), 1/((m:ℝ)+1)*h i := by
  have hi (i : ℕ) (_ : i ∈ range (m+1)) :
      IntervalIntegrable (fun q => bern q m (hit i)*h i) volume 0 1 :=
    ((bern_continuous _ _).mul continuous_const).intervalIntegrable _ _
  simp_rw [← bern_table _ m h]
  rw [intervalIntegral.integral_finsetSum hi]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_mul_const,uniform_count m i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem adjacent_integral {K : ℝ} (is : List (Fin k)) (hk : 4 ≤ (k:ℝ)) (hK : (k:ℝ) ≤ K)
    (A : ℝ) (j : ℕ) (hj : j < k) (h : ℕ → ℝ) :
    (∫ q in (0:ℝ)..1, levelDraw (adjacentLevels j q) is h) / k =
      ∑ r ∈ range (is.length+1), pairMass (listWindow is hk hK A).cells j r*h r := by
  have ht : below j is + ties j is ≤ is.length := by
    rw [← below_step]
    have hm : Monotone (fun i => below i is) :=
      monotone_nat_of_le_succ (fun i => by rw [below_step]; omega)
    exact (hm (show j+1 ≤ k from hj)).trans_eq (below_ends is).2
  simp_rw [adjacent_draw j hj]
  rw [average_bern,Finset.sum_div]
  have hb : blockSize (listWindow is hk hK A).cells j = ties j is := by
    change below (j+1) is - below j is = _
    rw [below_step,Nat.add_sub_cancel_left]
  unfold pairMass
  rw [show (listWindow is hk hK A).cells.c = (fun i => below i is) from rfl,hb]
  simp only [ite_mul,zero_mul,below_step]
  rw [← sum_filter]
  apply sum_bij (fun i _ => below j is + i)
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter,mem_range]
    omega
  · intro i _ l _ he
    omega
  · intro r hr
    simp only [mem_filter,mem_range] at hr
    exact ⟨r-below j is,mem_range.mpr (by omega),by omega⟩
  · intro i _
    have hk' : (0:ℝ)<k := by linarith
    rw [show (listWindow is hk hK A).k = k by rfl]
    field_simp

end Dropout

#print axioms Dropout.below_step
#print axioms Dropout.below_ends
#print axioms Dropout.two_levels
#print axioms Dropout.adjacent_draw
#print axioms Dropout.average_bern
#print axioms Dropout.adjacent_integral
