import Score
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (Q : Channel T) (x : Paper.Matrix n T)

def E (f : Paper.Matrix n T → ℝ) := ∑ y, outputWeight Q x y * f y

theorem E_const (r : ℝ) : E Q x (fun _ => r) = r := by
  simp [E, ← Finset.sum_mul]

theorem E_sum {I : Type} (s : Finset I) (f : I → Paper.Matrix n T → ℝ) :
    E Q x (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, E Q x (f i) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem E_add (f g : Paper.Matrix n T → ℝ) :
    E Q x (fun y => f y + g y) = E Q x f + E Q x g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem E_mul (c : ℝ) (f : Paper.Matrix n T → ℝ) :
    E Q x (fun y => c * f y) = c * E Q x f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem resample (i : Fin n) (f : Paper.Matrix n T → ℝ) :
    E Q x f = E Q x (fun y => ∑ z, Q.weight (x i) z * f (Function.update y i z)) := by
  let swap (r : Paper.Matrix n T × Row T) := (Function.update r.1 i r.2, r.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨y,z⟩
    simp [swap]
  let H (r : Paper.Matrix n T × Row T) :=
    outputWeight Q x r.1 * (Q.weight (x i) r.2 * f r.1)
  have h (y : Paper.Matrix n T) (z : Row T) : H (swap (y,z)) =
      outputWeight Q x y * (Q.weight (x i) z * f (Function.update y i z)) := by
    let A := Finset.univ.erase i
    have e : (∏ l ∈ A, Q.weight (x l) (Function.update y i z l)) =
        ∏ l ∈ A, Q.weight (x l) (y l) := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
    dsimp only [H,swap,outputWeight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun l => Q.weight (x l) (y l)) (Finset.mem_univ i),
        Function.update_self,e]
    ring
  have eq := Equiv.sum_comp (inv.toPerm swap) H
  change (∑ r, H (swap r)) = ∑ r, H r at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [h,← Finset.mul_sum] at eq
  refine Eq.trans ?_ eq.symm
  simp only [H,← Finset.mul_sum,← Finset.sum_mul,Q.mass,one_mul,E]

theorem E_one (i : Fin n) (f : Row T → ℝ) :
    E Q x (fun y => f (y i)) = ∑ z, Q.weight (x i) z * f z := by
  rw [resample Q x i]
  simp only [Function.update_self,E_const]

theorem E_two {i l : Fin n} (hil : i ≠ l) (f : Row T → Row T → ℝ) :
    E Q x (fun y => f (y i) (y l)) =
      ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * f z w := by
  rw [resample Q x i]
  simp only [Function.update_self,Function.update_of_ne hil.symm]
  rw [E_one Q x l (fun w => ∑ z, Q.weight (x i) z * f z w)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms E_two
end Sprint
