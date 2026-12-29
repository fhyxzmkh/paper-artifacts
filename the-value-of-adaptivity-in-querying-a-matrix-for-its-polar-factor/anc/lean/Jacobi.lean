import Resolvent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Real Matrix Finset Equiv
open scoped Matrix.Norms.Operator
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

lemma off_perm (σ : Perm I) (hs : σ ≠ 1) (i : I) :
    ∏ j ∈ univ.erase i, (1 : Mat) (σ j) j = 0 := by
  have h : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! hh
    apply hs
    ext j
    change σ j = j
    by_cases hj : j = i
    · subst j
      by_contra hm
      exact hm (σ.injective (hh _ hm))
    · exact hh j hj
  obtain ⟨j,hj,hne⟩ := h
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by simp [hne])

lemma det_at_identity {X : ℝ → Mat} {J : Mat} {s : ℝ}
    (d : DMat X J s) (h : X s = 1) :
    HasDerivAt (fun a => (X a).det) J.trace s := by
  let c := fun σ : Perm I => ((Perm.sign σ : ℤ) : ℝ)
  have term (σ : Perm I) :
      HasDerivAt (fun a => c σ * ∏ j, X a (σ j) j)
        (if σ = 1 then J.trace else 0) s := by
    have hp := (HasDerivAt.fun_finsetProd (u:=univ) (f':=fun i => J (σ i) i)
      (fun i _ => d (σ i) i)).const_mul (c σ)
    by_cases hs : σ = 1
    · subst σ
      simpa [c,h,Matrix.trace] using hp
    · simp only [h,off_perm σ hs,zero_smul,sum_const_zero,mul_zero] at hp
      simpa [hs] using hp
  have hh := HasDerivAt.fun_sum (u:=univ) (fun σ _ => term σ)
  simpa [Matrix.det_apply',c] using hh

lemma log_jacobi {X : ℝ → Mat} {J B : Mat} {s : ℝ}
    (d : DMat X J s) (h : B * X s = 1) :
    HasDerivAt (fun a => log (X a).det) (B*J).trace s := by
  have h1 := det_at_identity ((DMat.fixed B s).product d) h
  simp only [Matrix.zero_mul,zero_add,Matrix.det_mul] at h1
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at e
  have nz : B.det ≠ 0 := left_ne_zero_of_mul_eq_one e
  have nx : (X s).det ≠ 0 := right_ne_zero_of_mul_eq_one e
  have hd := h1.div_const B.det
  simp only [mul_div_cancel_left₀ _ nz] at hd
  have hl := hd.log nx
  rw [div_div,e,div_one] at hl
  exact hl

def logReg (t : ℝ) (X : Mat) := log (reg t X).det

theorem matrix_jacobi {X : ℝ → Mat} {J : Mat} {t s : ℝ} (ht : 0 < t)
    (dx : DMat X J s) :
    HasDerivAt (fun a => logReg t (X a)) (2*(Jᵀ*flux t (X s)).trace) s := by
  have hxt : DMat (fun y => (X y)ᵀ) Jᵀ s := fun i j => dx j i
  have ha : DMat (fun y => reg t (X y)) (Jᵀ*X s+(X s)ᵀ*J) s := by
    intro i j
    exact ((hxt.product dx) i j).const_add ((t^2 • (1:Mat)) i j)
  have h := log_jacobi ha (left_res ht (X s))
  rw [mul_add,trace_add,trace_mul_comm _ (Jᵀ * X s),Matrix.mul_assoc,
    ← trace_transpose (res t (X s)*((X s)ᵀ*J)),transpose_mul,transpose_mul,
    transpose_transpose,sym_res ht,Matrix.mul_assoc,← two_mul] at h
  exact h

end
end Polar

#print axioms Polar.off_perm
#print axioms Polar.det_at_identity
#print axioms Polar.log_jacobi
#print axioms Polar.matrix_jacobi
