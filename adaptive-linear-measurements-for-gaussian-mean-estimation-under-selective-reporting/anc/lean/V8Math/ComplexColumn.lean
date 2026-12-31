import V8Math.FockNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def complexColumn (B : κ → ι → ℝ) (z : κ → ℂ) (i : ι) := ∑ j, z j*(B j i:ℂ)

theorem complexColumn_pair (B : κ → ι → ℝ) (z : κ → ℂ) (x : ι → ℝ) :
    (∑ j, z j * (observeRows B x j:ℂ)) = ∑ i, complexColumn B z i * (x i:ℂ) := by
  simp only [observeRows,rowRead,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
    complexColumn,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem complexColumn_sq {B : κ → ι → ℝ} (ho : OrthoRows B) (z : κ → ℂ) :
    ∑ i, complexColumn B z i ^2 = ∑ j, z j ^2 := by
  classical
  have he (j k : κ) : (∑ i, (B j i:ℂ)*(B k i:ℂ)) = if j=k then 1 else 0 := by
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal (ho j k)
  calc
    _ = ∑ i, ∑ j, ∑ k, z j*z k*((B j i:ℂ)*(B k i:ℂ)) := by
      simp only [complexColumn,sq,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ j, ∑ k, z j*z k * ∑ i, (B j i:ℂ)*(B k i:ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [he,sq]

omit [Fintype ι] in
theorem complexColumn_conj (B : κ → ι → ℝ) (z : κ → ℂ) (i : ι) :
    complexColumn B (fun j => conj (z j)) i = conj (complexColumn B z i) := by
  simp only [complexColumn,map_sum,map_mul,Complex.conj_ofReal]

theorem shiftProduct_observe {B : κ → ι → ℝ} (ho : OrthoRows B) (z : κ → ℂ) (x : ι → ℝ) :
    shiftProduct z (observeRows B x) = shiftProduct (complexColumn B z) x := by
  simp only [shiftProduct,complexShift,← Complex.exp_sum,Finset.sum_sub_distrib,← Finset.sum_div,
    complexColumn_pair,complexColumn_sq ho]

open ContinuousLinearMap

def complexPull {B : κ → ι → ℝ} (ho : OrthoRows B) : ComplexL2 κ →L[ℂ] ComplexL2 ι :=
  (Lp.compMeasurePreservingₗᵢ ℂ (observeRows B) (gaussianRows_preserving ho)).toContinuousLinearMap

def complexProject {B : κ → ι → ℝ} (ho : OrthoRows B) : ComplexL2 ι →L[ℂ] ComplexL2 κ :=
  adjoint (complexPull ho)

theorem complexPull_vector {B : κ → ι → ℝ} (ho : OrthoRows B) (z : κ → ℂ) :
    complexPull ho (complexVector z) = complexVector (complexColumn B z) := by
  have h := gaussianRows_preserving ho
  apply Lp.ext
  have hp := Lp.coeFn_compMeasurePreserving (complexVector z) h
  have hq := h.quasiMeasurePreserving.ae (shiftProduct_lp z).coeFn_toLp
  have he : (fun x => complexPull ho (complexVector z) x) =ᵐ[gaussianRows ι]
      fun x => shiftProduct z (observeRows B x) := hp.trans hq
  filter_upwards [he,(shiftProduct_lp (complexColumn B z)).coeFn_toLp] with x hx hz
  exact hx.trans ((shiftProduct_observe ho z x).trans hz.symm)

theorem fockEvaluation_project {B : κ → ι → ℝ} (ho : OrthoRows B) (f : ComplexL2 ι)
    (z : κ → ℂ) :
    fockEvaluation (complexProject ho f) z = fockEvaluation f (complexColumn B z) := by
  rw [fockEvaluation,complexProject,adjoint_inner_right,complexPull_vector,fockEvaluation]
  have he : complexColumn B (fun j => conj (z j)) = fun i => conj (complexColumn B z i) :=
    funext (complexColumn_conj B z)
  rw [he]

end
end V8.RealModel
