import OneBatch
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.HausdorffDistance
open scoped Matrix.Norms.Frobenius
open Metric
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

def orthDistSq (X : Mat) := (infDist X (unitary Mat : Set Mat))^2

lemma fsq_norm (X : Mat) : fsq X = ‖X‖^2 := by
  rw [fsq_sum,frobenius_norm_def,← sqrt_eq_rpow,sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

lemma gap_frame (X : Mat) : nearFrame X (orthDistSq X) := by
  have h : (unitary Mat : Set Mat).Nonempty := ⟨1, (unitary Mat).one_mem⟩
  obtain ⟨O,ho,e⟩ := Matrix.isCompact_unitary.exists_infDist_eq_dist h X
  have a : Oᵀ*O=1 := by rw [← conjTranspose_eq_transpose_of_trivial];exact ho.1
  have b : O*Oᵀ=1 := by rw [← conjTranspose_eq_transpose_of_trivial];exact ho.2
  exact ⟨O,a,b,by rw [fsq_norm,orthDistSq,e,dist_eq_norm]⟩

lemma gap_cts : Continuous (orthDistSq (I:=I)) :=
  (continuous_infDist_pt _).pow 2

lemma gap_int (H : E →ₗ[ℝ] Mat) (A : Mat) :
    Integrable (fun x => orthDistSq (A+H x)) γ := by
  have hm : Continuous (fun x => orthDistSq (A+H x)) :=
    gap_cts.comp (continuous_const.add H.toContinuousLinearMap.continuous)
  apply ((integrable_const (2*fsq (A-1))).add ((fsq_mean H).1.const_mul 2)).mono'
    hm.aestronglyMeasurable
  filter_upwards with x
  change ‖orthDistSq (A+H x)‖ ≤ 2*fsq (A-1)+2*fsq (H x)
  have h : infDist (A+H x) (unitary Mat : Set Mat) ≤ dist (A+H x) 1 :=
    infDist_le_dist_of_mem (unitary Mat).one_mem
  rw [dist_eq_norm,show A+H x-1 = (A-1)+H x by abel] at h
  rw [orthDistSq,Real.norm_of_nonneg (sq_nonneg _),fsq_norm,fsq_norm]
  apply (pow_le_pow_left₀ infDist_nonneg (h.trans (norm_add_le _ _)) 2).trans
  nlinarith only [sq_nonneg (‖A-1‖-‖H x‖)]

theorem shift_obstruction (H : E →ₗ[ℝ] Mat) (A : Mat)
    {p z : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (hz : 0 ≤ z) (op : ∀ x, fsq (H x) ≤ z*‖x‖^2)
    (massCap : (∫ x, fsq (H x) ∂γ) ≤ p) :
    (∫ x, fsq (H x) ∂γ)/p ≤
      25/4 * quarter (√((∫ x, orthDistSq (A+H x) ∂γ)/p)) + √z := by
  apply one_batch H A hp dim hz op (sqrt_nonneg _) massCap (gap_int H A)
    (fun x => gap_frame _)
  rw [sq_sqrt (div_nonneg (integral_nonneg (μ:=γ) (f:=fun x => orthDistSq (A+H x)) fun x => sq_nonneg _) hp.le),
    mul_div_cancel₀ _ hp.ne']

end
end Polar

#print axioms Polar.fsq_norm
#print axioms Polar.gap_frame
#print axioms Polar.gap_cts
#print axioms Polar.gap_int
#print axioms Polar.shift_obstruction
