import ProductLaw
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (Q : Channel T) (x : Paper.Matrix n T)

def Center (i : Fin n) (f : Paper.Matrix n T → ℝ) : Prop :=
  ∀ y, ∑ z, Q.weight (x i) z * f (Function.update y i z) = 0

def Avoid (i : Fin n) (g : Paper.Matrix n T → ℝ) : Prop :=
  ∀ y z, g (Function.update y i z) = g y

theorem independent_zero {i : Fin n} {f g : Paper.Matrix n T → ℝ}
    (hf : Center Q x i f) (hg : Avoid i g) : E Q x (fun y => f y * g y) = 0 := by
  rw [resample Q x i]
  simp only [hg _ _, ← mul_assoc, ← Finset.sum_mul, hf _, zero_mul, E_const]

structure ArrayLaw (R : Fin n → Fin n → Paper.Matrix n T → ℝ) : Prop where
  symm : ∀ i l, R i l = R l i
  ctr : ∀ i l, Center Q x i (R i l)
  dep : ∀ i k m, i ≠ k → i ≠ m → Avoid i (R k m)

variable {Q x} {R : Fin n → Fin n → Paper.Matrix n T → ℝ}

lemma disjoint_zero (h : ArrayLaw Q x R) (i l k m : Fin n) (hik : i ≠ k) (him : i ≠ m) :
    E Q x (fun y => R i l y * R k m y) = 0 :=
  independent_zero Q x (h.ctr i l) (h.dep _ _ _ hik him)

theorem pair_cov (h : ArrayLaw Q x R) (i l k m : Fin n) :
    E Q x (fun y => R i l y * R k m y) =
    (if i=k then (if l=m then E Q x (fun y => R i l y ^ 2) else 0) else 0) +
    (if i=m then (if l=k then (if i=l then 0 else E Q x (fun y => R i l y ^ 2)) else 0)
       else 0) := by
  by_cases ha : i=k ∧ l=m
  · obtain ⟨rfl,rfl⟩ := ha
    by_cases e : i=l <;> simp [e,sq]
  by_cases hb : i=m ∧ l=k
  · obtain ⟨rfl,rfl⟩ := hb
    have ne : i≠l := by grind
    simp [ne,h.symm l i,sq]
  have z : E Q x (fun y => R i l y * R k m y) = 0 := by
    by_cases c : i≠k ∧ i≠m
    · exact disjoint_zero h i l k m c.1 c.2
    by_cases d : l≠k ∧ l≠m
    · rw [h.symm i l]; exact disjoint_zero h l i k m d.1 d.2
    simp_rw [mul_comm (R i l _) (R k m _)]
    by_cases e : k≠i ∧ k≠l
    · exact disjoint_zero h k m i l e.1 e.2
    rw [h.symm k m]
    exact disjoint_zero h m k i l (by grind) (by grind)
  rw [z]
  split_ifs <;> first | norm_num1; done | grind

def total (R : Fin n → Fin n → Paper.Matrix n T → ℝ) (y : Paper.Matrix n T) :=
  ∑ i, ∑ l, R i l y

theorem centered_total (h : ArrayLaw Q x R) : E Q x (total R) = 0 := by
  unfold total
  rw [E_sum _ _ _ (fun i y => ∑ l, R i l y)]
  apply Finset.sum_eq_zero
  intro i _
  rw [E_sum _ _ _ (R i)]
  apply Finset.sum_eq_zero
  intro l _
  rw [resample Q x i]
  simp only [(h.ctr i l) _,E_const]

theorem variance_identity (h : ArrayLaw Q x R) :
    E Q x (fun y => total R y ^ 2) =
    ∑ i, ∑ l, (E Q x (fun y => R i l y ^ 2) +
      if i=l then 0 else E Q x (fun y => R i l y ^ 2)) := by
  let A (i l k m : Fin n) (y : Paper.Matrix n T) := R i l y * R k m y
  have e (y : Paper.Matrix n T) : total R y ^ 2 = ∑ i, ∑ l, ∑ k, ∑ m, A i l k m y := by
    simp only [total,sq,Finset.sum_mul,Finset.mul_sum,A]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [e]
  rw [E_sum _ _ _ (fun i y => ∑ l, ∑ k, ∑ m, A i l k m y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_sum _ _ _ (fun l y => ∑ k, ∑ m, A i l k m y)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [E_sum _ _ _ (fun k y => ∑ m, A i l k m y)]
  simp_rw [E_sum Q x Finset.univ (A i l _)]
  simp only [A,pair_cov h,Finset.sum_add_distrib, Fintype.sum_ite_eq]
  congr 1
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

#print axioms variance_identity
end Sprint
