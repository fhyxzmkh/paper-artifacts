import MatrixBounds
import ProductHeat
import Mathlib.Analysis.Calculus.MeanValue
open Matrix Real MeasureTheory Finset
open scoped Matrix.Norms.Operator
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Mat" => Matrix I I ℝ
local notation "K" => Fin (n+1)
local notation "V" => (K → ℝ)

variable {t : ℝ}

lemma c_logReg (ht : 0 < t) : Continuous (logReg (I:=I) t) := by
  have cr : Continuous (reg (I:=I) t) :=
    continuous_const.add (continuous_id.matrix_transpose.mul continuous_id)
  exact cr.matrix_det.log fun X => ((isUnit_iff_isUnit_det _).mp (reg_unit ht X)).ne_zero

lemma hess_path {X : ℝ → Mat} {J : Mat} {s : ℝ} (ht : 0 < t) (dx : HasDerivAt X J s) :
    HasDerivAt (fun a => heatGrad t J (X a)) (heatHess t J (X s)) s := by
  have hb := path_entry (((diff_res ht (X s)).comp s dx.differentiableAt).hasDerivAt)
  have d := path_entry dx
  have hxt : DMat (fun y => (X y)ᵀ) Jᵀ s := fun i j => d j i
  have ha : DMat (fun y => reg t (X y)) (Jᵀ*X s+(X s)ᵀ*J) s := by
    intro i j
    exact ((hxt.product d) i j).const_add ((t^2 • (1:Mat)) i j)
  have h := directional_hessian d hb ha (fun y => right_res ht (X y)) (left_res ht (X s))
  simp only [Function.comp_apply,res_swap ht] at h
  exact h

def perturb (Y : Mat) (J : K → Mat) (z : V) := Y + ∑ i, z i • J i

omit [Fintype I] [DecidableEq I] in
lemma pert_zero (Y : Mat) (J : K → Mat) : perturb Y J 0 = Y := by simp [perturb]

omit [Fintype I] [DecidableEq I] in
lemma c_pert (Y : Mat) (J : K → Mat) : Continuous (perturb Y J) := by
  unfold perturb
  fun_prop

lemma radial_log (ht : 0 < t) (Y : Mat) (J : K → Mat) (z : V) (a : ℝ) :
    HasDerivAt (fun r : ℝ => logReg t (perturb Y J (r • z)))
      (∑ i, z i * heatGrad t (J i) (perturb Y J (a • z))) a := by
  have d : HasDerivAt (fun r : ℝ => perturb Y J (r • z)) (∑ i, z i • J i) a := by
    simp only [perturb,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
    simpa only [one_smul] using! ((hasDerivAt_id' a).smul_const (∑ i, z i • J i)).const_add Y
  have h := matrix_jacobi ht (path_entry d)
  simp only [Matrix.transpose_sum,transpose_smul,Matrix.sum_mul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  unfold heatGrad
  ring

lemma coord_log (ht : 0 < t) (Y : Mat) (J : K → Mat) (i : K) (w : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun a => heatGrad t (J i) (perturb Y J (slot i w a)))
      (heatHess t (J i) (perturb Y J (slot i w x))) x := by
  apply hess_path (X:=fun a => perturb Y J (slot i w a)) ht
  have eq (a : ℝ) : perturb Y J (slot i w a) =
      perturb Y J (slot i w 0) + a • J i := by
    have ev (j : K) : slot i w a j • J j =
        slot i w 0 j • J j + if j=i then a • J i else 0 := by
      induction j using i.succAboveCases <;> simp [slot]
    unfold perturb
    rw [Finset.sum_congr (s₁:=univ) rfl (fun j _ => ev j)]
    simp [sum_add_distrib,add_assoc]
  have e : (fun a => perturb Y J (slot i w a)) =
      fun a => perturb Y J (slot i w 0) + a • J i := funext eq
  rw [e]
  simpa only [one_smul] using! ((hasDerivAt_id' x).smul_const (J i)).const_add
    (perturb Y J (slot i w 0))

lemma integr_log (ht : 0 < t) (Y : Mat) (J : K → Mat)
    (C : ℝ) (bound : ∀ i X, ‖heatGrad t (J i) X‖ ≤ C) (a : ℝ) :
    Integrable (fun z : V => logReg t (perturb Y J (a • z))) (normals (n+1)) := by
  have hb : Integrable (fun z : V => ∑ i, ‖(a • z) i‖ * C) (normals (n+1)) := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul]
    exact integrable_finsetSum _ fun i _ => ((coord_int i).norm.const_mul ‖a‖).mul_const C
  have mc := (c_logReg ht).comp ((c_pert Y J).comp
    (show Continuous (fun z : V => a • z) by fun_prop))
  refine (hb.add (integrable_const ‖logReg t Y‖)).mono' mc.aestronglyMeasurable ?_
  filter_upwards with z
  let v := a • z
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun r : ℝ => logReg t (perturb Y J (r • v)))
    (f':=fun r => ∑ i, v i * heatGrad t (J i) (perturb Y J (r • v)))
    (C:=∑ i, ‖v i‖ * C)
    (fun r _ => (radial_log ht Y J v r).hasDerivWithinAt)
    (fun r _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound i _) (norm_nonneg _)))
  rw [one_smul,zero_smul,pert_zero] at h
  exact (norm_le_norm_sub_add _ (logReg t Y)).trans (add_le_add h le_rfl)

theorem all_bounds (ht : 0 < t) (J : K → Mat) :
    ∃ C : ℝ, ∀ i X, ‖heatGrad t (J i) X‖ ≤ C ∧ ‖heatHess t (J i) X‖ ≤ C := by
  choose c hc using (fun i => line_bounds ht (J i))
  refine ⟨∑ i, |c i|,fun i X => ?_⟩
  have h := (le_abs_self (c i)).trans (single_le_sum
    (f:=fun j => |c j|) (fun j _ => abs_nonneg _) (mem_univ i))
  exact ⟨(hc i X).1.trans h,(hc i X).2.trans h⟩

/-- The endpoint heat formula with all analytic hypotheses discharged
for the regularized matrix log determinant and a finite list of probes. -/
theorem logdet_heat (ht : 0 < t) {p : ℝ} (hp : 0 < p) (Y : Mat) (J : K → Mat) :
    (∫ s in (0:ℝ)..1, (∑ i, ∫ z : V,
      heatHess t (J i) (perturb Y J (√(s/p) • z)) ∂normals (n+1))/(2*p^2)) =
    (∫ z : V, logReg t (perturb Y J (√(1/p) • z)) ∂normals (n+1))/p - logReg t Y / p := by
  obtain ⟨C,h⟩ := all_bounds ht J
  let D : HeatData n := {
    f := fun z => logReg t (perturb Y J z)
    g := fun i z => heatGrad t (J i) (perturb Y J z)
    h := fun i z => heatHess t (J i) (perturb Y J z)
    M := C
    N := C
    cf := (c_logReg ht).comp (c_pert Y J)
    cg := fun i => (c_first ht (J i)).comp (c_pert Y J)
    ch := fun i => (c_second ht (J i)).comp (c_pert Y J)
    bg := fun i X => (h i _).1
    bh := fun i X => (h i _).2
    radial := radial_log ht Y J
    coord := coord_log ht Y J
    int := integr_log ht Y J C (fun i X => (h i X).1) }
  have e := product_interpolation D hp
  rw [show D.f 0 = logReg t Y by change logReg t (perturb Y J 0) = _;rw [pert_zero]] at e
  exact e

end
end Polar

#print axioms Polar.c_logReg
#print axioms Polar.hess_path
#print axioms Polar.pert_zero
#print axioms Polar.c_pert
#print axioms Polar.radial_log
#print axioms Polar.coord_log
#print axioms Polar.integr_log
#print axioms Polar.all_bounds
#print axioms Polar.logdet_heat
