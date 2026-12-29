import ShiftBound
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

def centerAt (F : E →ₗ[ℝ] Mat) (q : Policy E) (s : ℕ) (x : E) :=
  F (est (play q s) x)

def distanceAt (p : ℝ) (F : E →ₗ[ℝ] Mat) (q : Policy E) (s : ℕ) :=
  √((∫ x, orthDistSq (centerAt F q s x) ∂γ)/p)

def incAt (p : ℝ) (F : E →ₗ[ℝ] Mat) (q : Policy E) (s t : ℕ) :=
  (∫ x, fsq (centerAt F q t x - centerAt F q s x) ∂γ)/p

lemma gap_meas (F : E →ₗ[ℝ] Mat) (q : Policy E) (s : ℕ) :
    Measurable (fun x => orthDistSq (centerAt F q s x)) :=
  (gap_cts.comp F.toContinuousLinearMap.continuous).measurable.comp (est_meas (play q s))

lemma norm_inc_meas (F : E →ₗ[ℝ] Mat) (q : Policy E) (s t : ℕ) :
    Measurable (fun x => ‖centerAt F q t x - centerAt F q s x‖) := by
  simp only [centerAt,← map_sub]
  exact F.toContinuousLinearMap.continuous.norm.measurable.comp
    ((est_meas _).sub (est_meas _))

omit [DecidableEq I] in
lemma center_int {F : E →ₗ[ℝ] Mat} {z : ℝ} (scale : ∀ x, fsq (F x) = z*‖x‖^2)
    (q : Policy E) (s : ℕ) :
    Integrable (fun x => fsq (centerAt F q s x)) γ := by
  simp only [centerAt,scale]
  exact (est_sq_int _).const_mul _

lemma gap_bound (X : Mat) :
    orthDistSq X ≤ 2*fsq X + 2*(Fintype.card I : ℝ) := by
  have h : infDist X (unitary Mat : Set Mat) ≤ dist X 1 :=
    infDist_le_dist_of_mem (unitary Mat).one_mem
  rw [dist_eq_norm] at h
  apply (pow_le_pow_left₀ infDist_nonneg (h.trans (norm_sub_le _ _)) 2).trans
  have e : ‖(1:Mat)‖^2 = (Fintype.card I : ℝ) := by
    rw [← fsq_norm,fsq,transpose_one,one_mul,trace_one]
  rw [fsq_norm]
  nlinarith only [e,sq_nonneg (‖X‖-‖(1:Mat)‖)]

lemma center_gap_int {F : E →ₗ[ℝ] Mat} {z : ℝ} (scale : ∀ x, fsq (F x) = z*‖x‖^2)
    (q : Policy E) (s : ℕ) :
    Integrable (fun x => orthDistSq (centerAt F q s x)) γ := by
  apply (((center_int scale q s).const_mul 2).add
    (integrable_const (2*(Fintype.card I : ℝ)))).mono'
      (gap_meas F q s).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ orthDistSq _ from sq_nonneg _)]
  exact gap_bound _

lemma center_inc_int {F : E →ₗ[ℝ] Mat} {z : ℝ} (scale : ∀ x, fsq (F x) = z*‖x‖^2)
    (q : Policy E) (s t : ℕ) :
    Integrable (fun x => fsq (centerAt F q t x - centerAt F q s x)) γ := by
  apply (((center_int scale q t).add (center_int scale q s)).const_mul 2).mono'
  · simp only [fsq_norm]
    exact ((norm_inc_meas F q s t).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,fsq_norm, Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖centerAt F q t x‖-‖centerAt F q s x‖)]

lemma dist_lip {F : E →ₗ[ℝ] Mat} {z p : ℝ}
    (scale : ∀ x, fsq (F x) = z*‖x‖^2) (q : Policy E) (s t : ℕ) :
    distanceAt p F q s ≤ distanceAt p F q t + √(incAt p F q s t) := by
  let r (j : ℕ) (x : E) := infDist (centerAt F q j x) (unitary Mat : Set Mat)
  let v (x : E) := ‖centerAt F q t x - centerAt F q s x‖
  have hm : Measurable v := norm_inc_meas F q s t
  have h (x : E) : r s x ≤ r t x + v x := by
    apply (infDist_le_infDist_add_dist (y:=centerAt F q t x)).trans_eq
    rw [dist_comm,dist_eq_norm]
  have hv : Integrable (fun x => v x^2) γ := by
    simpa only [fsq_norm] using center_inc_int scale q s t
  have c := rms_triangle (f:=r s) (g:=r t) (h:=v) (fun _ => infDist_nonneg)
    (fun _ => infDist_nonneg) (fun _ => norm_nonneg _)
    (((continuous_infDist_pt _).comp F.toContinuousLinearMap.continuous).measurable.comp (est_meas (play q t))).aestronglyMeasurable
    hm.aestronglyMeasurable (center_gap_int scale q t) hv h
  unfold distanceAt incAt
  have hr (j) : 0 ≤ ∫ x, orthDistSq (centerAt F q j x) ∂γ :=
    integral_nonneg (fun x => sq_nonneg _)
  rw [Real.sqrt_div (hr s),Real.sqrt_div (hr t),
    Real.sqrt_div (integral_nonneg (μ:=γ) (fun x => fsq_pos (centerAt F q t x - centerAt F q s x))),
    ← add_div]
  simp only [fsq_norm]
  exact div_le_div_of_nonneg_right c (sqrt_nonneg _)

lemma gap_zero : orthDistSq (0:Mat) = (Fintype.card I : ℝ) := by
  have h : (unitary Mat : Set Mat).Nonempty := ⟨1, (unitary Mat).one_mem⟩
  obtain ⟨O,ho,e⟩ := Matrix.isCompact_unitary.exists_infDist_eq_dist h (0:Mat)
  rw [orthDistSq,e,dist_zero_left,← fsq_norm,fsq,← conjTranspose_eq_transpose_of_trivial,
    show Oᴴ*O=1 from ho.1,trace_one]

end
end Polar

#print axioms Polar.gap_meas
#print axioms Polar.norm_inc_meas
#print axioms Polar.center_int
#print axioms Polar.gap_bound
#print axioms Polar.center_gap_int
#print axioms Polar.center_inc_int
#print axioms Polar.dist_lip
#print axioms Polar.gap_zero
