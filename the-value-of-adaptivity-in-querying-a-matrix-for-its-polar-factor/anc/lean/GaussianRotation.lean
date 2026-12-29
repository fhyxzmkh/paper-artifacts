import Ensemble
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.LIntegral
open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Vec" => (J → ℝ)
local notation "Sq" => (J → J → ℝ)
local notation "Mat" => Matrix J J ℝ

lemma real_char (L : ℝ →L[ℝ] ℝ) :
    charFunDual γ L = Complex.exp (-(L 1 : ℂ)^2 / 2) := by
  have he : charFunDual γ L = charFun γ (L 1) := by
    rw [charFunDual_apply,charFun_apply]
    apply integral_congr_ae
    filter_upwards with x
    have h : L x = x * L 1 := by simpa using L.map_smul x (1:ℝ)
    rw [h,Real.inner_apply,mul_comm]
  rw [he,γ,charFun_gaussianReal]
  simp [neg_div]

def basisCoeff (L : Sq →L[ℝ] ℝ) : Mat :=
  Matrix.of fun i j => L (Pi.single i (Pi.single j (1:ℝ)))

lemma char_row (L : Vec →L[ℝ] ℝ) :
    charFunDual (rowLaw n) L = Complex.exp
      (-(↑(∑ j, (L (Pi.single j 1))^2) : ℂ) / (2 * dim n)) := by
  let S : Vec →L[ℝ] Vec := (√(dim n))⁻¹ • ContinuousLinearMap.id ℝ _
  have e : scaled (n:=n) = S := by
    ext x i
    simp [scaled,S,div_eq_mul_inv,mul_comm]
  rw [rowLaw,e,charFunDual_map,normals,charFunDual_pi]
  simp_rw [real_char]
  rw [← Complex.exp_sum]
  congr 1
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    show ∀ z, S z = (√(dim n))⁻¹ • z from fun _ => rfl,map_smul,smul_eq_mul,
    Complex.ofReal_sum,← Complex.ofReal_pow,mul_pow,inv_pow,sq_sqrt (dim_pos n).le,
    Complex.ofReal_mul,Complex.ofReal_inv]
  rw [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem matrix_char (L : Sq →L[ℝ] ℝ) :
    charFunDual (ensemble n) L = Complex.exp
      (-↑((basisCoeff L)ᵀ * basisCoeff L).trace / (2*(dim n:ℂ))) := by
  rw [ensemble,iid,charFunDual_pi]
  simp_rw [char_row]
  rw [← Complex.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,← Complex.ofReal_sum]
  have he (X : Mat) : (Xᵀ*X).trace = ∑ i, ∑ j, (X i j)^2 := by
    rw [Finset.sum_comm (f:=fun i j => (X i j)^2)]
    simp [Matrix.trace,Matrix.mul_apply,sq]
  rw [he]
  rfl

lemma represent (L : Sq →L[ℝ] ℝ) (x : Sq) :
    L x = ((basisCoeff L)ᵀ * Matrix.of x).trace := by
  have he (i j : J) :
      L (Pi.single i (Pi.single j (x i j))) = basisCoeff L i j * x i j := by
    have e : (Pi.single i (Pi.single j (x i j)) : Sq) =
        x i j • Pi.single i (Pi.single j (1:ℝ)) := by
      ext k l
      by_cases hi : i=k
      · subst k; simp [Pi.single_apply]
      · simp [Ne.symm hi]
    rw [e,map_smul,smul_eq_mul,mul_comm]
    rfl
  have e : x = ∑ i, ∑ j, (Pi.single i (Pi.single j (x i j)) : Sq) := by
    ext k l
    simp [Finset.sum_apply,Pi.single_apply,ite_apply]
  conv_lhs => rw [e,map_sum]
  simp_rw [map_sum,he]
  rw [Finset.sum_comm]
  simp [Matrix.trace,Matrix.mul_apply]

def spin (U V : Mat) (x : Sq) : Sq := fun i j => (U * Matrix.of x * Vᵀ) i j

def spinL (U V : Mat) : Sq →L[ℝ] Sq :=
  LinearMap.toContinuousLinearMap {
    toFun := spin U V
    map_add' := by
      intro x y
      ext i j
      change (U * (Matrix.of x + Matrix.of y) * Vᵀ) i j = _
      rw [Matrix.mul_add,Matrix.add_mul]
      rfl
    map_smul' := by
      intro a x
      ext i j
      change (U * (a • Matrix.of x) * Vᵀ) i j = _
      rw [Matrix.mul_smul,Matrix.smul_mul]
      rfl }

lemma coeff_spin (L : Sq →L[ℝ] ℝ) (U V : Mat) :
    basisCoeff (L.comp (spinL U V)) = Uᵀ * basisCoeff L * V := by
  ext i j
  let a : Sq := Pi.single i (Pi.single j 1)
  change L (spin U V a) = _
  rw [represent]
  change ((basisCoeff L)ᵀ * (U * Matrix.of a * Vᵀ)).trace = _
  have ha : Matrix.of a = single i j 1 := by
    ext k l
    simp [a,Pi.single_apply,Matrix.single_apply,ite_apply,ite_and,eq_comm]
  rw [ha,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  have h (B : Mat) : (B * single i j 1).trace = B j i := by
    simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,ite_and]
  rw [h,← Matrix.transpose_apply (Uᵀ * basisCoeff L * V),transpose_mul,transpose_mul,
    transpose_transpose]

theorem spin_preserves (U V : Mat) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    MeasurePreserving (spin U V) (ensemble n) (ensemble n) := by
  refine ⟨(spinL U V).measurable,?_⟩
  change (ensemble n).map (spinL U V) = _
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map,matrix_char,matrix_char,coeff_spin]
  have eq (Y : Mat) : ((Uᵀ*Y*V)ᵀ*(Uᵀ*Y*V)).trace = (Yᵀ*Y).trace := by
    rw [transpose_mul,transpose_mul,transpose_transpose]
    calc
      _ = (Vᵀ * (Yᵀ*(U*Uᵀ)*Y)*V).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one,trace_mul_cycle,hv,Matrix.one_mul]
  rw [eq]

end
end Polar

#print axioms Polar.real_char
#print axioms Polar.char_row
#print axioms Polar.matrix_char
#print axioms Polar.represent
#print axioms Polar.coeff_spin
#print axioms Polar.spin_preserves
