import Heat
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Real MeasureTheory Filter Topology ProbabilityTheory
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "V" => (Fin (n+1) → ℝ)
abbrev normals (n : ℕ) := Measure.pi (fun _ : Fin n => γ)

abbrev slot (i : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ) : V :=
  i.insertNth (α:=fun _ => ℝ) x y

lemma coord_int (i : Fin (n+1)) :
    Integrable (fun z : V => z i) (normals (n+1)) :=
  (measurePreserving_eval (α:=fun _ => ℝ) (fun _ => γ) i).integrable_comp_of_integrable
    (show Integrable (fun x : ℝ => x) γ from
      (memLp_id_gaussianReal 1).integrable (by norm_num))

lemma split_normal (i : Fin (n+1)) {f : V → ℝ} (hf : Integrable f (normals (n+1))) :
    (∫ z, f z ∂normals (n+1)) =
      ∫ y, ∫ x, f (slot i y x) ∂γ ∂normals n := by
  have mp := (measurePreserving_piFinSuccAbove (α:=fun _ => ℝ) (fun _ => γ) i).symm
  rw [← mp.integral_comp' f]
  exact integral_prod_symm _ (mp.integrable_comp_of_integrable hf)

lemma weighted_integrable (i : Fin (n+1)) {g : V → ℝ} {M : ℝ}
    (cg : Continuous g) (bg : ∀ z, ‖g z‖ ≤ M) :
    Integrable (fun z : V => z i * g z) (normals (n+1)) := by
  apply ((coord_int i).norm.mul_const M).mono'
    (show Continuous (fun z : V => z i * g z) by fun_prop).aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bg _) (norm_nonneg _)

theorem product_stein (i : Fin (n+1)) {g h : V → ℝ} {M N : ℝ}
    (cg : Continuous g) (ch : Continuous h) (bg : ∀ z, ‖g z‖ ≤ M) (bh : ∀ z, ‖h z‖ ≤ N)
    (D : ∀ y x, HasDerivAt (fun t => g (slot i y t)) (h (slot i y x)) x) :
    (∫ z : V, z i * g z ∂normals (n+1)) = ∫ z, h z ∂normals (n+1) := by
  have ih : Integrable h (normals (n+1)) :=
    (integrable_const N).mono' ch.aestronglyMeasurable (ae_of_all _ bh)
  rw [split_normal i (weighted_integrable i cg bg),split_normal i ih]
  apply integral_congr_ae
  filter_upwards with y
  have cs : Continuous (slot i y) := Continuous.finInsertNth (A:=fun _ => ℝ) (g:=fun _ : ℝ => y) i continuous_id continuous_const
  have ix : Integrable (fun x : ℝ => x) γ :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  simp only [show ∀ x, slot i y x i = x from fun x => Fin.insertNth_apply_same _ _ _]
  apply stein (D y)
  · exact (integrable_const M).mono' (cg.comp cs).aestronglyMeasurable
      (ae_of_all _ fun _ => bg _)
  · exact (integrable_const N).mono' (ch.comp cs).aestronglyMeasurable
      (ae_of_all _ fun _ => bh _)
  · apply (ix.norm.mul_const M).mono'
      (continuous_id.mul (cg.comp cs)).aestronglyMeasurable
    filter_upwards with x
    change ‖x * g (slot i y x)‖ ≤ ‖x‖ * M
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bg _) (norm_nonneg _)

structure HeatData (n : ℕ) where
  f : (Fin (n+1) → ℝ) → ℝ
  g : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ
  h : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ
  M : ℝ
  N : ℝ
  cf : Continuous f
  cg : ∀ i, Continuous (g i)
  ch : ∀ i, Continuous (h i)
  bg : ∀ i z, ‖g i z‖ ≤ M
  bh : ∀ i z, ‖h i z‖ ≤ N
  radial : ∀ (z : (Fin (n+1) → ℝ)) (a : ℝ),
    HasDerivAt (fun t : ℝ => f (t • z)) (∑ i, z i * g i (a • z)) a
  coord : ∀ i y x, HasDerivAt (fun t => g i (slot i y t)) (h i (slot i y x)) x
  int : ∀ a : ℝ, Integrable (fun z : (Fin (n+1) → ℝ) => f (a • z)) (normals (n+1))

variable (D : HeatData n)

lemma scale_slot (i : Fin (n+1)) (y : Fin n → ℝ) (x a : ℝ) :
    a • slot i y x = slot i (a • y) (a*x) := by
  ext j
  induction j using i.succAboveCases
  · simp [slot]
  · simp [slot]

lemma scaled_stein (i : Fin (n+1)) (a : ℝ) :
    (∫ z : V, z i * D.g i (a • z) ∂normals (n+1)) =
      a * ∫ z : V, D.h i (a • z) ∂normals (n+1) := by
  rw [← integral_const_mul]
  refine product_stein i (M:=D.M) (N:=‖a‖*D.N)
    (g:=fun z : V => D.g i (a • z)) (h:=fun z : V => a * D.h i (a • z))
    ((D.cg i).comp (show Continuous (fun z : V => a • z) by fun_prop))
    (continuous_const.mul ((D.ch i).comp (show Continuous (fun z : V => a • z) by fun_prop)))
    (fun _ => D.bg _ _) ?_ ?_
  · intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (D.bh _ _) (norm_nonneg _)
  · intro y x
    simp only [scale_slot]
    simpa [Function.comp_def,mul_comm] using
      (D.coord i (a • y) (a*x)).comp x ((hasDerivAt_id' x).const_mul a)

def expected (a : ℝ) := ∫ z : V, D.f (a • z) ∂normals (n+1)
def curvature (a : ℝ) := ∑ i, ∫ z : V, D.h i (a • z) ∂normals (n+1)

theorem expected_deriv (a : ℝ) :
    HasDerivAt (expected D) (a * curvature D a) a := by
  have hb : Integrable (fun z : V => ∑ i, ‖z i‖ * D.M) (normals (n+1)) :=
    integrable_finsetSum _ fun i _ => (coord_int i).norm.mul_const D.M
  have hm (i : Fin (n+1)) (t : ℝ) : Continuous (fun z : V => D.g i (t • z)) :=
    (D.cg i).comp (show Continuous (fun z : V => t • z) by fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun (t : ℝ) (z : V) => D.f (t • z))
    (F':=fun (t : ℝ) (z : V) => ∑ i, z i * D.g i (t • z))
    (s:=Set.univ) (by simp)
    (Eventually.of_forall fun t => (D.int t).aestronglyMeasurable) (D.int a)
    (show Continuous (fun z : V => ∑ i, z i * D.g i (a • z)) from
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul (hm i a)).aestronglyMeasurable
    (ae_of_all _ fun z t _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (D.bg i _) (norm_nonneg _)))
    hb (ae_of_all _ fun z t _ => D.radial z t)
  have h := hd.2
  rw [integral_finsetSum _ (fun i _ => weighted_integrable i (hm i a)
    (fun _ => D.bg i _))] at h
  simp_rw [scaled_stein D] at h
  unfold curvature
  rw [Finset.mul_sum]
  exact h

theorem heat_path {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    HasDerivAt (fun t => expected D (√(t/p))/p)
      (curvature D (√(s/p))/(2*p^2)) s := by
  have h := (expected_deriv D (√(s/p))).comp s
    ((Real.hasDerivAt_sqrt (div_pos hs hp).ne').comp s ((hasDerivAt_id' s).div_const p))
  convert h.div_const p using 1
  · rfl
  have hx : 0 < √(s/p) := by positivity
  field_simp

theorem product_interpolation {p : ℝ} (hp : 0 < p) :
    (∫ t in (0:ℝ)..1, curvature D (√(t/p))/(2*p^2)) =
      expected D (√(1/p))/p - D.f 0 / p := by
  have ce : Continuous (expected D) := continuous_iff_continuousAt.mpr fun a =>
    (expected_deriv D a).continuousAt
  have cc : Continuous (curvature D) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_of_dominated
      (fun a => ((D.ch i).comp (show Continuous (fun z : V => a • z) by fun_prop)).aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => D.bh _ _) (integrable_const D.N)
      (ae_of_all _ fun z => (D.ch i).comp (show Continuous (fun a : ℝ => a • z) by fun_prop))
  have h0 : expected D 0 = D.f 0 := by simp [expected]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun t => expected D (√(t/p))/p) zero_le_one
    (by fun_prop) (fun s hs => heat_path D hs.1 hp)
    ((show Continuous (fun t => curvature D (√(t/p))/(2*p^2)) by fun_prop).intervalIntegrable _ _)]
  simp [h0]

end
end Polar

#print axioms Polar.coord_int
#print axioms Polar.split_normal
#print axioms Polar.weighted_integrable
#print axioms Polar.product_stein
#print axioms Polar.scale_slot
#print axioms Polar.scaled_stein
#print axioms Polar.expected_deriv
#print axioms Polar.heat_path
#print axioms Polar.product_interpolation
