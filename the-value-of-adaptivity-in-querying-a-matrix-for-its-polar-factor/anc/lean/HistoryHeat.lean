import Mathlib.Analysis.Matrix.MeasurableSpace
import LogDetHeat
import AveragedHeat
open Matrix Real MeasureTheory Finset
open scoped Matrix.Norms.Operator
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Mat" => Matrix I I ℝ
local notation "Arr" => (I → I → ℝ)
local notation "K" => Fin (n+1)
local notation "V" => (K → ℝ)

variable {t : ℝ}
set_option maxHeartbeats 650000 in
theorem compact_bounds (ht : 0 < t) {S : Set Mat} (hs : IsCompact S) :
    ∃ C : ℝ, ∀ J ∈ S, ∀ X, ‖heatGrad t J X‖ ≤ C ∧ ‖heatHess t J X‖ ≤ C := by
  let R := cubeMat (I:=I) (√((1/t^2)/t^2))
  let F := cubeMat (I:=I) (√(1/(4*t^2)))
  have kr : IsCompact R := isCompact_Icc
  have kf : IsCompact F := isCompact_Icc
  let g := fun z : Mat × Arr × Arr × Arr =>
    let J := z.1
    let y := z.2
    ‖2*(Jᵀ*Matrix.of y.1).trace‖ +
    ‖2*((Jᵀ*(t^2 • Matrix.of y.2.1)*J*Matrix.of y.2.2).trace -
      (((Matrix.of y.1)ᵀ * J)^2).trace)‖
  have cg : Continuous g := by
    have co : Continuous (fun x : Arr => Matrix.of x) := continuous_matrixOf.mpr continuous_id
    unfold g
    dsimp only
    fun_prop
  obtain ⟨C,hC⟩ := (hs.prod (kf.prod (kr.prod kr))).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨C,fun J hJ X => ?_⟩
  have hh : ‖‖heatGrad t J X‖ + ‖heatHess t J X‖‖ ≤ C :=
    hC (J,fun i j => flux t X i j, fun i j => res t Xᵀ i j, fun i j => res t X i j)
      ⟨hJ,in_cube (flux t X) (flux_bound ht X),in_cube (res t Xᵀ) (res_bound ht Xᵀ),
        in_cube (res t X) (res_bound ht X)⟩
  rw [Real.norm_of_nonneg (by positivity)] at hh
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hh,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hh⟩

lemma joint_hess (ht : 0 < t) :
    Continuous (fun z : Mat × Mat => heatHess t z.1 z.2) := by
  have fr : Continuous (fun z : Mat × Mat => flux t z.2) :=
    (diff_flux ht).continuous.comp continuous_snd
  have br : Continuous (fun z : Mat × Mat => res t z.2) :=
    (diff_res ht).continuous.comp continuous_snd
  have ar : Continuous (fun z : Mat × Mat => res t z.2ᵀ) :=
    (diff_res ht).continuous.comp continuous_snd.matrix_transpose
  unfold heatHess
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype I] [DecidableEq I] in
lemma meas_pert (Y : Ω → Mat) (J : Ω → K → Mat) (z : Ω → V)
    (my : Measurable Y) (mj : ∀ i, Measurable (fun w => J w i))
    (mz : Measurable z) :
    Measurable (fun w => perturb (Y w) (J w) (z w)) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [perturb,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Measurable.add my.eval_matrix
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_pi_apply i).comp mz).mul (mj i).eval_matrix

lemma meas_hess (ht : 0 < t) {Y J : Ω → Mat} (my : Measurable Y) (mj : Measurable J) :
    Measurable (fun w => heatHess t (J w) (Y w)) := by
  have h : Continuous (fun z : Arr × Arr => heatHess t (Matrix.of z.1) (Matrix.of z.2)) :=
    (joint_hess (I:=I) ht).comp (show Continuous (fun z : Arr × Arr => (Matrix.of z.1,Matrix.of z.2)) from
      (continuous_matrixOf.mpr continuous_fst).prodMk (continuous_matrixOf.mpr continuous_snd))
  have ey : Measurable (fun w i j => Y w i j) := Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => my.eval_matrix
  have ej : Measurable (fun w i j => J w i j) := Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => mj.eval_matrix
  have c := h.measurable.comp (ej.prodMk ey)
  exact c

set_option maxHeartbeats 220000 in
theorem history_heat (ht : 0 < t) {p : ℝ} (hp : 0 < p)
    (Y : Ω → Mat) (J : Ω → K → Mat)
    (my : Measurable Y) (mj : ∀ i, Measurable (fun w => J w i))
    {S : Set Mat} (hs : IsCompact S) (mem : ∀ w i, J w i ∈ S) :
    (∫ s in Set.Ioc (0:ℝ) 1, ∫ w,
      (∑ i, ∫ z : V, heatHess t (J w i) (perturb (Y w) (J w) (√(s/p) • z))
        ∂normals (n+1))/(2*p^2) ∂μ) =
    ∫ w, (∫ z : V, logReg t (perturb (Y w) (J w) (√(1/p) • z))
      ∂normals (n+1))/p - logReg t (Y w)/p ∂μ := by
  obtain ⟨C,h⟩ := compact_bounds ht hs
  let D : Ω → HeatData n := fun w => {
    f := fun z => logReg t (perturb (Y w) (J w) z)
    g := fun i z => heatGrad t (J w i) (perturb (Y w) (J w) z)
    h := fun i z => heatHess t (J w i) (perturb (Y w) (J w) z)
    M := C
    N := C
    cf := (c_logReg ht).comp (c_pert _ _)
    cg := fun i => (c_first ht _).comp (c_pert _ _)
    ch := fun i => (c_second ht _).comp (c_pert _ _)
    bg := fun i X => (h _ (mem w i) _).1
    bh := fun i X => (h _ (mem w i) _).2
    radial := radial_log ht _ _
    coord := coord_log ht _ _
    int := integr_log ht _ _ C (fun i X => (h _ (mem w i) X).1) }
  have hm : Measurable (fun z : Ω × ℝ => integrand (D z.1) p z.2) := by
    unfold integrand curvature
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i _
    let f := fun z : (Ω × ℝ) × V =>
      heatHess t (J z.1.1 i) (perturb (Y z.1.1) (J z.1.1) (√(z.1.2/p) • z.2))
    have mJ (i : K) : Measurable (fun z : (Ω × ℝ) × V => J z.1.1 i) :=
      (mj i).comp (measurable_fst.comp measurable_fst)
    have mf : Measurable f := by
      have hm' : Measurable (fun z : (Ω × ℝ) × V =>
          perturb (Y z.1.1) (J z.1.1) (√(z.1.2/p) • z.2)) := by
        exact meas_pert (Ω:=(Ω × ℝ) × V) (I:=I) (n:=n) (fun z => Y z.1.1) (fun z => J z.1.1)
          (fun z => √(z.1.2/p) • z.2) (my.comp (measurable_fst.comp measurable_fst)) mJ
          (by fun_prop)
      exact meas_hess (Ω:=(Ω × ℝ) × V) (I:=I) ht hm' (mJ i)
    change Measurable (fun z : Ω × ℝ => ∫ v, f (z,v) ∂normals (n+1))
    have htint := mf.stronglyMeasurable.integral_prod_right' (ν:=normals (n+1))
    exact htint.measurable
  have e := averaged_heat (μ:=μ) D hp hm (integrable_const C)
  have he (w) : (D w).f 0 = logReg t (Y w) := by
    change logReg t (perturb (Y w) (J w) 0) = _
    rw [pert_zero]
  simp_rw [he] at e
  exact e

end
end Polar

#print axioms Polar.compact_bounds
#print axioms Polar.joint_hess
#print axioms Polar.meas_pert
#print axioms Polar.meas_hess
#print axioms Polar.history_heat
