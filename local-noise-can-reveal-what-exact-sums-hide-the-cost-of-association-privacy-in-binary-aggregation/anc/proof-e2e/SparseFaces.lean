import BlockChannel
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Preprint.Triple
open Paper Sprint
variable {m : ℕ}
abbrev Mode := Fin 3 × Bool
def fill (d : Mode) : X := fun j => if j = d.1 + 1 then d.2 else !d.2
def ok (d : Mode) (y : X) : ℤ := if ∀ j, j ≠ d.1 → y j = fill d j then 1 else 0

theorem countModes : ∀ y, ∑ d, ok d y = 2 * allowed y := by decide +kernel

def free (d : Fin m → Mode) :=
  Finset.univ.filter fun k : Fin (m*3) =>
    (finProdFinEquiv.symm k).2 = (d (finProdFinEquiv.symm k).1).1
def fixed (d : Fin m → Mode) := (blocks m).symm (fun i => fill (d i))

theorem splitFace (d : Fin m → Mode) (y : Row (m*3)) :
    faceMass (free d) (fixed d) y = ∏ i, ((ok (d i) (blocks m y i) : ℝ)/2) := by
  unfold faceMass
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hf (j : Fin 3) : finProdFinEquiv (i,j) ∈ free d ↔ j = (d i).1 := by
    simp only [free,Finset.mem_filter,Finset.mem_univ,Equiv.symm_apply_apply,true_and]
  have he (j : Fin 3) : fixed d (finProdFinEquiv (i,j)) = fill (d i) j :=
    congrFun (congrFun ((blocks m).apply_symm_apply (fun i => fill (d i))) i) j
  simp only [hf,he]
  let z := blocks m y i
  change (∏ j, if j = (d i).1 then (1:ℝ)/2 else if z j = fill (d i) j then 1 else 0) =
    (ok (d i) z : ℝ)/2
  unfold ok
  split
  next h =>
    rw [Finset.prod_eq_single (d i).1]
    · simp
    · intro j _ hj
      simp [hj,h j hj]
    · simp
  next h =>
    push Not at h
    obtain ⟨j,hj,hz⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,hz])]
    simp

def prior (_d : Fin m → Mode) : ℝ := ∏ _i : Fin m, (1:ℝ)/Fintype.card Mode
theorem priorMass : ∑ d : Fin m → Mode, prior d = 1 := by
  unfold prior
  rw [← Fintype.prod_sum (fun (_ : Fin m) (_ : Mode) => (1:ℝ)/Fintype.card Mode)]
  simp [Mode]

theorem sparseFaces (q : MaskLaw (m*3)) : Faces (processed q) (1/3) := by
  refine ⟨Fin m → Mode, inferInstance, prior, free, fixed, fun d =>
    Finset.prod_nonneg fun _ _ => by positivity, priorMass, ?_, ?_⟩
  · intro y
    rw [productLaw]
    simp_rw [prior,splitFace,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i d => (1:ℝ)/Fintype.card Mode * ((ok d (blocks m y i):ℝ)/2))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum,countModes]
    simp [prob,Mode]
    ring
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    let f := fun (l : Fin m) (d : Mode) =>
      (1:ℝ)/6 * if l = i then (if j = d.1 then (1:ℝ) else 0) else 1
    have h (d : Fin m → Mode) :
        (if finProdFinEquiv (i,j) ∈ free d then prior d else 0) = ∏ l, f l (d l) := by
      simp only [free,Finset.mem_filter,Finset.mem_univ,Equiv.symm_apply_apply,true_and,
        f,Finset.prod_mul_distrib,Finset.prod_ite_eq',ite_true,prior]
      simp [Mode]
    simp_rw [h]
    rw [← Fintype.prod_sum f, Finset.prod_eq_single i]
    · norm_num [f,Mode,Fintype.sum_prod_type,← Finset.mul_sum]
    · intro l _ hl
      norm_num [f,hl,Mode]
    · simp
end Preprint.Triple
