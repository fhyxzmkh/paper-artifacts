import OrderMixing
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate

variable {V : Type} [Fintype V]

def trim (z : Mat V) (s : Finset V) : Mat V :=
  fun i j => if i ∈ s ∨ j ∈ s then 0 else z i j

theorem trim_cap {z : Mat V} {B : ℝ} (hc : Cap z B) (s : Finset V) :
    Cap (trim z s) B := by
  intro f
  let M := 1 + ∑ i, |f i|
  have h (i) : |f i| < M := by
    have ht := single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _) (mem_univ i)
    unfold M;linarith
  let u := fun i => if i ∈ s then M else f i
  let v := fun i => if i ∈ s then -M else f i
  have he : pay z u + pay z v = 2 * pay (trim z s) f := by
    simp only [pay,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hi := abs_lt.mp (h i)
    have hj := abs_lt.mp (h j)
    by_cases ha : i ∈ s <;> by_cases hb : j ∈ s <;>
      simp [trim,u,v,cmp,ha,hb,hi.1,hi.2,hj.1,hj.2,hi.1.not_gt,hj.2.not_gt] 
    split_ifs <;> ring
  linarith [hc u,hc v]

theorem trim_drop {z : Mat V} {B : ℝ} (hz : Anti z) (hc : Cap z B) (s : Finset V) :
    total z ≤ total (trim z s) + 2 * (Real.sqrt s.card * (9*B)) := by
  let m := fun i j => if j ∈ s then |z i j| else 0
  have h (i) : (∑ j, m i j) ≤ Real.sqrt s.card * Real.sqrt (∑ j, z i j ^ 2) := by
    simp only [m,← sum_filter,filter_mem_eq_inter,univ_inter]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have ht := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => |z i j|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum] at hh
  have hl := hh.trans (mul_le_mul_of_nonneg_left (cap_rms hz hc) (Real.sqrt_nonneg _))
  have hle : total z ≤ total (trim z s) + ((∑ i, ∑ j, m i j) + ∑ j, ∑ i, m i j) := by
    simp only [total,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have eq : |z j i| = |z i j| := by rw [hz j i,abs_neg]
    unfold m trim
    rw [eq]
    split_ifs <;> first | linarith [abs_nonneg (z i j),abs_zero (α := ℝ)] | tauto
  rw [← sum_comm (f := m)] at hle
  linarith

theorem trim_regular {z : Mat V} {C R t : ℝ} (hz : Anti z) (hc : Cap z (C * num V))
    (ht : 0 < t) (hp : 0 < R) (hr : 9*C ≤ R*t^2) :
    ∃ w : Mat V, Anti w ∧ Cap w (C * num V) ∧ Regular w R ∧ total w ≤ total z ∧
      total z ≤ total w + 18*C*t*num V*Real.sqrt (num V) := by
  let s := univ.filter fun i => R < Real.sqrt (∑ j, z i j ^ 2)
  have hb : (s.card:ℝ) ≤ t^2*num V := by
    have hh : (s.card:ℝ)*R ≤ ∑ i, Real.sqrt (∑ j, z i j ^ 2) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply (sum_le_sum (s := s) (fun i hi => (mem_filter.mp hi).2.le)).trans
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hh,cap_rms hz hc,mul_le_mul_of_nonneg_right hr (show 0 ≤ num V by positivity)]
  refine ⟨trim z s,?_,trim_cap hc _,?_,?_,?_⟩
  · intro i j
    unfold trim
    simp only [or_comm (a := i ∈ s),hz i j]; split <;> simp
  · intro i
    by_cases hi : i ∈ s
    · simp [trim,hi,sq_nonneg]
    have h : Real.sqrt (∑ j, z i j ^ 2) ≤ R := le_of_not_gt (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
    apply le_trans _ (Real.sqrt_le_iff.mp h).2
    apply sum_le_sum
    intro j _
    unfold trim
    split <;> simp [sq_nonneg]
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold trim
    split <;> simp
  · have hb' := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le] at hb'
    have hc0 : 0 ≤ C*num V := by
      have h := hc (fun _ => 0)
      simpa [pay,cmp] using h
    nlinarith only [trim_drop hz hc s,mul_le_mul_of_nonneg_right hb' hc0]

end Certificate