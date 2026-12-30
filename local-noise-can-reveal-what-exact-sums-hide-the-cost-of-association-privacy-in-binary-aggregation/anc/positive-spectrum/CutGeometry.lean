import ProjectedGain
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Paper Sprint Positive Filter Topology
namespace Spectral
variable {T : ℕ} {Q : Channel T} {γ K : ℝ}

def norm2 (v : Fin T → ℝ) := ∑ i, v i^2
def act (M : Fin T → Fin T → ℝ) (v : Fin T → ℝ) (i : Fin T) := ip (M i) v
def Spec (Q : Channel T) (v : Fin T → ℝ) (a : Fin T) := ∑ i, U Q i a * v i

lemma diag_action (Q : Channel T) (w v : Fin T → ℝ) (i : Fin T) :
    act (form Q w) v i = ∑ a, U Q i a * (w a * Spec Q v a) := by
  simp only [act,ip,form,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Spec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ortho_norm (A : Fin T → Fin T → ℝ)
    (h : ∀ i j, (∑ a, A a i * A a j) = if i=j then 1 else 0) (v : Fin T → ℝ) :
    norm2 (act A v) = norm2 v := by
  simp only [norm2,act,ip,sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have he (j : Fin T) :
      ∑ a, A a i * v i * (A a j * v j) = (if i=j then 1 else 0) * (v i * v j) := by
    rw [← h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [he,ite_mul]

lemma spec_norm (Q : Channel T) (v : Fin T → ℝ) : norm2 (Spec Q v) = norm2 v :=
  ortho_norm (fun a i => U Q i a) (row Q) v

lemma op_form (Q : Channel T) (w v : Fin T → ℝ) {L : ℝ} (h : ∀ a, |w a| ≤ L) :
    norm2 (act (form Q w) v) ≤ L^2 * norm2 v := by
  have he : act (form Q w) v = act (U Q) (fun a => w a * Spec Q v a) :=
    funext (diag_action Q w v)
  rw [he,ortho_norm _ (col Q)]
  conv_rhs => rw [← spec_norm Q v]
  unfold norm2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h a).trans (le_abs_self L))) (sq_nonneg _)

theorem low_norm (hf : Faces Q γ) (hg : 0 < γ) (hk : 0 < K) (v : Fin T → ℝ) :
    norm2 (act (low Q K) v) ≤ K^2 * norm2 v := by
  apply op_form
  intro a
  unfold keep
  split
  · next h => rw [mul_one,abs_of_pos (hg.trans_le (floor_ev hf a))];exact h
  · simpa using hk.le

lemma diag_act (M : Fin T → Fin T → ℝ) (i j : Fin T) :
    act M (fun t => if t=j then 1 else 0) i = M i j := by
  simp [act,ip,mul_ite]

lemma low_column (hf : Faces Q γ) (hg : 0 < γ) (hk : 0 < K) (j : Fin T) :
    (∑ i, (low Q K i j)^2) ≤ K^2 := by
  have h := low_norm hf hg hk (fun i => if i=j then 1 else 0)
  simpa [norm2,diag_act,ite_pow] using h

lemma low_symm (Q : Channel T) (K : ℝ) (i j : Fin T) : low Q K i j = low Q K j i := by
  unfold low form
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem missing_rows (hf : Faces Q γ) (hg : 0 < γ) (hk : 0 < K) (E : Finset (Fin T)) :
    (∑ j, ∑ i ∈ E, (low Q K i j)^2) ≤ (E.card:ℝ)*K^2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g:=fun _ => K^2) ?_).trans_eq (by simp)
  intro i _
  simp_rw [low_symm Q K i]
  exact low_column hf hg hk i

lemma H_contraction (Q : Channel T) (K : ℝ) (v : Fin T → ℝ) :
    norm2 (act (H Q K) v) ≤ norm2 v := by
  have h := op_form Q (keep Q K) v (L:=1) (fun a => by unfold keep;split <;> simp)
  simpa [H] using h

theorem residual_row (hf : Faces Q γ) (hg : 0 < γ) (hk : 0 < K) (i : Fin T) :
    ∑ j, ((if j=i then 1 else 0) - H Q K i j)^2 ≤ 1/K := by
  have h : (∑ j, (H Q K i j)^2) = H Q K i i := by simp only [sq];exact proj Q K i i
  have e (j : Fin T) :
      ((if j=i then 1 else 0) - H Q K i j)^2 =
      (if j=i then 1-2*H Q K i j else 0) + (H Q K i j)^2 := by
    split <;> ring
  simp only [e,Finset.sum_add_distrib,h,Fintype.sum_ite_eq']
  linarith only [proj_ge hf hg hk i]

#print axioms low_norm
#print axioms missing_rows
#print axioms residual_row
end Spectral
