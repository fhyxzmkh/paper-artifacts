import V8Math.EvenPoincare
import V8Math.DropSum

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}

def slopeVector (B : κ → Option ι → ℝ) (x : κ → ℝ) :=
  appendReal (fun i => columnDrop B (some i) x) 0

def scoreGradient (B : κ → Option ι → ℝ) (x : κ → ℝ) :=
  capBiasUnit • observeRows B (slopeVector B x)

omit [Fintype ι] in
theorem slopeVector_cont (B : κ → Option ι → ℝ) : Continuous (slopeVector B) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_const
  | some i => exact columnDrop_cont B (some i)

theorem scoreGradient_cont (B : κ → Option ι → ℝ) : Continuous (scoreGradient B) := by
  have h := slopeVector_cont B
  unfold scoreGradient observeRows rowRead
  fun_prop

theorem scoreGradient_read (B : κ → Option ι → ℝ) (x v : κ → ℝ) :
    rowRead (scoreGradient B x) v =
      ∑ i, capBiasUnit*columnDrop B (some i) x*axisArg B (some i) v := by
  rw [scoreGradient,rowRead_scale,rowRead_symm]
  change capBiasUnit*rowRead v (fun j => rowRead (B j) (slopeVector B x)) = _
  rw [← rowRead_mix,rowRead,Fintype.sum_option]
  simp only [slopeVector,appendReal,mul_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : rowMix B v (some i) = axisArg B (some i) v := by
    simp [rowMix,axisArg,rowRead,readColumn,mul_comm]
  rw [h]
  ring

omit [Fintype ι] in
theorem axisArg_deriv (i : Option ι) (x : ℝ → κ → ℝ) (v : κ → ℝ) (t : ℝ)
    (hd : ∀ j, HasDerivAt (fun s => x s j) (v j) t) :
    HasDerivAt (fun s => axisArg B i (x s)) (axisArg B i v) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun j r => B j i*x r j)
    (fun j _ => (hd j).const_mul _)

omit [Fintype ι] in
theorem projectedTerm_deriv {i : Option ι} (hl : leverage B i ≤ 1/2)
    (x : ℝ → κ → ℝ) (v : κ → ℝ) (t : ℝ) (hd : ∀ j, HasDerivAt (fun s => x s j) (v j) t) :
    HasDerivAt (fun s => projectedTerm B i (x s))
      (capBiasUnit*columnDrop B i (x t)*axisArg B i v) t := by
  have h := axisArg_deriv (B := B) i x v t hd
  have hh := (h.const_mul capBiasUnit).sub
    ((oddGaussianTail_deriv _).comp t (h.div_const (leftoverSd B i)))
  have hp : 0 < 1-leverage B i := by linarith
  have he : -(axisArg B i (x t)/leftoverSd B i)^2/2 =
      -(axisArg B i (x t))^2/(2*(1-leverage B i)) := by
    rw [div_pow,leftoverSd,Real.sq_sqrt hp.le]
    field_simp
  rw [he] at hh
  convert hh using 1
  · rfl
  · unfold columnDrop scoreDrop scoreKernel leftoverSd
    ring

theorem projectedSum_gradient (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    HasRowGradient (projectedSum B) (scoreGradient B) := by
  intro x v t hd
  rw [scoreGradient_read]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i r => projectedTerm B (some i) (x r))
    (fun i _ => projectedTerm_deriv (hl i) x v t hd)

theorem scoreGradient_pointwise (ho : OrthoRows B) (x : κ → ℝ) :
    rowEnergy (scoreGradient B) x ≤ capBiasUnit^2*dropSum B x := by
  have h := contraction_energy ho (slopeVector B x)
  rw [Fintype.sum_option] at h
  have he : (slopeVector B x none)^2 = 0 := by simp [slopeVector,appendReal]
  rw [he,zero_add] at h
  simp only [scoreGradient,rowEnergy,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end
end V8.RealModel
