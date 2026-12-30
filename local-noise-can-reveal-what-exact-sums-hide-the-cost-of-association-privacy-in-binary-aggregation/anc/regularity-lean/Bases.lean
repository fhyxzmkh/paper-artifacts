import Paper.Cube

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Paper
namespace Sprint

variable {T U : ℕ}

abbrev Book (T : ℕ) := Fin T → Row T

def dot (x y : Row T) : ℝ := ∑ i, sign (x i) * sign (y i)

def ortho (u : Book T) : Prop :=
  ∀ i j, dot (u i) (u j) = if i = j then (T : ℝ) else 0

def trn (u : Book T) : Book T := fun i j => u j i

structure Frame (T : ℕ) where
  u : Book T
  v : Book T
  tau : Fin T → ℝ
  hu : ortho u
  hv : ortho v
  hut : ortho (trn u)
  hvt : ortho (trn v)
  cross : ∀ j k, (dot (u j) (v k))^2 = T
  balance : ∑ j, tau j = 0
  unit : ∀ j, (tau j)^2 = 1

def tens (u : Book T) (v : Book U) : Book (T*U) :=
  fun j k => maskWith (fun _ : Fin 1 =>
    u (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1)
    (fun _ => v (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2) 0

theorem dot_tens (u u' : Book T) (v v' : Book U) (i j : Fin (T*U)) :
    dot (tens u v i) (tens u' v' j) =
    dot (u (finProdFinEquiv.symm i).1) (u' (finProdFinEquiv.symm j).1) *
    dot (v (finProdFinEquiv.symm i).2) (v' (finProdFinEquiv.symm j).2) := by
  unfold dot
  rw [← (finProdFinEquiv (m := T) (n := U)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [tens, Equiv.symm_apply_apply, sign_maskWith]
  ring

theorem ortho_tens {u : Book T} {v : Book U} (hu : ortho u) (hv : ortho v) :
    ortho (tens u v) := by
  intro i j
  rw [dot_tens, hu, hv]
  by_cases e : i = j
  · simp [e]
  · have ne : (finProdFinEquiv.symm i : Fin T × Fin U) ≠ finProdFinEquiv.symm j :=
      fun h => e (finProdFinEquiv.symm.injective h)
    rw [ite_eq_right e]
    split_ifs with h k
    · exact (ne (Prod.ext h k)).elim
    all_goals ring

def frame4 : Frame 4 :=
  let u : Book 4 := fun i j => decide (i = j)
  let v : Book 4 := fun i j => if j = 0 then !(u i j) else u i j
  { u := u, v := v, tau := ![1,1,-1,-1]
    hu := by intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [dot, u, Fin.sum_univ_four, sign]
    hv := by intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [dot, u, v, Fin.sum_univ_four, sign]
    hut := by intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [dot, trn, u, Fin.sum_univ_four, sign]
    hvt := by intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [dot, trn, u, v, Fin.sum_univ_four, sign]
    cross := by intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [dot, u, v, Fin.sum_univ_four, sign]
    balance := by norm_num [Fin.sum_univ_four]
    unit := by intro j; fin_cases j <;> norm_num }

def Frame.tensor (f : Frame T) (g : Frame U) : Frame (T*U) where
  u := tens f.u g.u
  v := tens f.v g.v
  tau := fun i => f.tau (finProdFinEquiv.symm i : Fin T × Fin U).1
  hu := ortho_tens f.hu g.hu
  hv := ortho_tens f.hv g.hv
  hut := ortho_tens f.hut g.hut
  hvt := ortho_tens f.hvt g.hvt
  cross := by
    intro i j
    rw [dot_tens, mul_pow, f.cross, g.cross, Nat.cast_mul]
  balance := by
    rw [← (finProdFinEquiv (m := T) (n := U)).sum_comp, Fintype.sum_prod_type]
    simp [← Finset.mul_sum, f.balance]
  unit := fun _ => f.unit _

def frame : (m : ℕ) → Frame (4^(m+1))
  | 0 => frame4
  | m+1 => (frame m).tensor frame4

#print axioms frame
end Sprint

