import Dilation
import EigKernel
import ActualGram
open Unitary
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

def pointGram (H : E →ₗ[ℝ] Mat) (x : E) := (H x)ᵀ * H x

def meanGram (H : E →ₗ[ℝ] Mat) := Matrix.of (fun i j => ∫ x, pointGram H x i j ∂γ)

omit [DecidableEq I] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma point_pos (H : E →ₗ[ℝ] Mat) (x : E) : (pointGram H x).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,pointGram] using
    posSemidef_conjTranspose_mul_self (H x)

omit [DecidableEq I] in
lemma point_mom (H : E →ₗ[ℝ] Mat) (i j : I) :
    (fun x => pointGram H x i j) ∈ moments E :=
  mom_mat_mul (fun x => (H x)ᵀ) H (fun i j => mom_entry H j i) (mom_entry H) i j

omit [DecidableEq I] in
lemma mean_pos (H : E →ₗ[ℝ] Mat) : (meanGram H).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [isHermitian_iff_isSymm]
    ext i j
    simp only [meanGram,transpose_apply,Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ (fun x => congrArg (fun M : Mat => M i j)
      (isHermitian_iff_isSymm.mp (point_pos H x).isHermitian).eq))
  intro v
  have hi (i j : I) := (mom_int (point_mom H i j)).mul_const (v j)
  have h := integral_nonneg (μ:=γ) (fun x =>
    (posSemidef_iff_dotProduct_mulVec.mp (point_pos H x)).2 v)
  simp only [dotProduct,mulVec,meanGram,Matrix.of_apply] at h ⊢
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => hi i j)).const_mul _)] at h
  simp_rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi _ j),integral_mul_const] at h
  exact h

omit [DecidableEq I] in
lemma mean_pair (H : E →ₗ[ℝ] Mat) (A : Mat) :
    (∫ x, (A*pointGram H x).trace ∂γ) = (A*meanGram H).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,meanGram,Matrix.of_apply]
  have h (i j : I) := (mom_int (point_mom H j i)).const_mul (A i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_const_mul]

def entryG (H : E →ₗ[ℝ] Mat) (i j : I) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => H x i j
    map_add' := by simp
    map_smul' := by simp }

omit [DecidableEq I] in
lemma actual_entry (H : E →ₗ[ℝ] Mat) (i j : I) (x : E) :
    (∑ l, (gvar (entryG H l i)) * (gvar (entryG H l j))).val x = pointGram H x i j := by
  change ((moments E).subtype (∑ l, gvar (entryG H l i) * gvar (entryG H l j))) x = _
  rw [map_sum,Finset.sum_apply]
  rfl

lemma cube_int (H : E →ₗ[ℝ] Mat) :
    Integrable (fun x => (pointGram H x ^ 3).trace) γ := by
  have h := trace_int (dilate H) 6
  simp_rw [dilate_six] at h
  simpa only [pointGram,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul] using
    h.const_mul (2:ℝ)⁻¹

def gramFluct (H : E →ₗ[ℝ] Mat) := gramVar (expectG E) (fun i j => gvar (entryG H i j))

lemma centered_scalar {f : E → ℝ} (hf : f ∈ moments E) :
    Integrable (fun x => (f x - ∫ y, f y ∂γ)^2) γ ∧
    (∫ x, (f x - ∫ y, f y ∂γ)^2 ∂γ) =
      (∫ x, f x^2 ∂γ) - (∫ y, f y ∂γ)^2 := by
  have h := mom_int hf
  have g : Integrable (fun x => f x ^ 2) γ := mom_int ((moments E).pow_mem hf 2)
  let m := ∫ x, f x ∂γ
  have eq (x : E) : (f x-m)^2 = f x^2 - (2*m)*f x + m^2 := by ring
  change Integrable (fun x => (f x-m)^2) γ ∧ (∫ x, (f x-m)^2 ∂γ) = _
  simp_rw [eq]
  refine ⟨(g.sub (h.const_mul _)).add (integrable_const _),?_⟩
  erw [integral_add (g.sub (h.const_mul (2*m))) (integrable_const _),
    integral_sub g (h.const_mul _),integral_const_mul,integral_const]
  simp [m]
  ring

theorem gram_integral (H : E →ₗ[ℝ] Mat) :
    Integrable (fun x => ((pointGram H x - meanGram H)^2).trace) γ ∧
    (∫ x, ((pointGram H x - meanGram H)^2).trace ∂γ) = gramFluct H := by
  have eq (x : E) : ((pointGram H x - meanGram H)^2).trace =
      ∑ i, ∑ j, (pointGram H x i j - ∫ y, pointGram H y i j ∂γ)^2 := by
    let S := pointGram H x - meanGram H
    have hs : Sᵀ = S := (isHermitian_iff_isSymm.mp
      ((point_pos H x).isHermitian.sub (mean_pos H).isHermitian)).eq
    change (S^2).trace = _
    rw [sq,show S*S = S*Sᵀ by rw [hs]]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,S,
      Matrix.sub_apply,meanGram,Matrix.of_apply,sq]
  simp_rw [eq]
  have hi (i j : I) := (centered_scalar (point_mom H i j)).1
  have row (i : I) := integrable_finsetSum univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  rw [integral_finsetSum _ (fun i _ => row i)]
  unfold gramFluct gramVar
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  rw [(centered_scalar (point_mom H i j)).2]
  simp only [expectG,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Subring.coe_pow,Pi.pow_apply,actual_entry]

end
end Polar

#print axioms Polar.point_pos
#print axioms Polar.point_mom
#print axioms Polar.mean_pos
#print axioms Polar.mean_pair
#print axioms Polar.actual_entry
#print axioms Polar.cube_int
#print axioms Polar.centered_scalar
#print axioms Polar.gram_integral
