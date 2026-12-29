import CenterDistance
import BatchSpend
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

lemma conditional_shift {F : E →ₗ[ℝ] Mat} {p z : ℝ} (hp : 0 < p) 
    (dim : (Fintype.card I : ℝ)=p) (hz : 0 ≤ z)
    (scale : ∀ x, fsq (F x) = z*‖x‖^2) {q : Policy E} {s t : ℕ}
    (hst : s ≤ t) (fixed : blockFixed q s t) (budget : ∀ y, z*spent q t y ≤ p) (x : E) :
    (∫ w, fsq (centerAt F q t (fresh q s x w) - centerAt F q s (fresh q s x w)) ∂γ)/p ≤
    25/4 * quarter (√((∫ w, orthDistSq (centerAt F q t (fresh q s x w)) ∂γ)/p)) + √z := by
  let M := F.comp (jump q s t x).toLinearMap
  have op (w : E) : fsq (M w) ≤ z*‖w‖^2 := by
    change fsq (F (jump q s t x w)) ≤ _
    rw [scale]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((jump_le q hst x w).trans (est_le _ _)) _) hz
  have mass : (∫ w, fsq (M w) ∂γ) ≤ p := by
    change (∫ w, fsq (F (jump q s t x w)) ∂γ) ≤ p
    simp_rw [scale,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (jump_paid (q:=q) hst x) hz).trans (budget x)
  have e1 (w : E) : centerAt F q s (fresh q s x w) = centerAt F q s x := by
    unfold centerAt est
    rw [fresh_history]
  have e2 (w : E) : centerAt F q t (fresh q s x w) = centerAt F q s x + M w := by
    unfold centerAt
    rw [after_fresh q hst fixed,map_add];rfl
  simp_rw [e1,e2,add_sub_cancel_left]
  exact shift_obstruction M _ hp dim hz op mass

theorem block_cost {F : E →ₗ[ℝ] Mat} {p z : ℝ} (hp : 0 < p)
    (dim : (Fintype.card I : ℝ)=p) (hz : 0 ≤ z)
    (scale : ∀ x, fsq (F x) = z*‖x‖^2) {q : Policy E} {s t : ℕ}
    (hst : s ≤ t) (fixed : blockFixed q s t) (budget : ∀ x, z*spent q t x ≤ p) :
    incAt p F q s t ≤ 25/4*quarter (distanceAt p F q t) + √z := by
  let f (x : E) := fsq (centerAt F q t x - centerAt F q s x)
  let g (x : E) := orthDistSq (centerAt F q t x)
  have mf : Measurable f := by
    simp only [f,fsq_norm]
    exact (norm_inc_meas F q s t).pow_const _
  obtain ⟨fi,fe⟩ := fresh_average q s mf (center_inc_int scale q s t)
  obtain ⟨gi,ge⟩ := fresh_average q s (gap_meas F q t) (center_gap_int scale q t)
  have ng (x : E) : 0 ≤ (∫ w, g (fresh q s x w) ∂γ)/p :=
    div_nonneg (integral_nonneg (fun w => show 0 ≤ g _ from sq_nonneg _)) hp.le
  have c := condition_step (gi.div_const p) ng (fi.div_const p)
    (ae_of_all _ (conditional_shift hp dim hz scale hst fixed budget))
  rw [integral_div,integral_div,fe,ge] at c
  exact c

theorem batch_distance {F : E →ₗ[ℝ] Mat} {p z : ℝ} (hp : 0 < p)
    (dim : (Fintype.card I : ℝ)=p) (hz : 0 ≤ z)
    (scale : ∀ x, fsq (F x) = z*‖x‖^2) (q : Policy E) (b : ℕ → ℕ) (B : ℕ)
    (init : b 0 = 0) (ordered : Monotone b)
    (blocks : ∀ j < B, blockFixed q (b j) (b (j+1)))
    (budget : ∀ x, z*spent q (b B) x ≤ p) :
    barrier B (quarter z) ≤ distanceAt p F q (b B) := by
  let d (j : ℕ) := distanceAt p F q (b j)
  have st : min 1 (d 0) = 1 := by
    unfold d
    rw [init]
    simp [distanceAt,centerAt,est,play,initial,gap_zero,dim,hp.ne']
  have pos (j : ℕ) : 0 ≤ d j := sqrt_nonneg _
  refine (finite_barrier (fun j => min 1 (d j)) _ B st
    (fun j => le_min zero_le_one (pos j)) ?_).trans (min_le_right _ _)
  intro j hj
  have cap (x : E) := (mul_le_mul_of_nonneg_left
    (spend_mono q x (ordered (show j+1 ≤ B from hj))) hz).trans (budget x)
  exact backward_step (pos (j+1)) (block_cost hp dim hz scale (ordered (Nat.le_succ j))
    (blocks j hj) cap) (dist_lip scale q _ _)

end
end Polar

#print axioms Polar.conditional_shift
#print axioms Polar.block_cost
#print axioms Polar.batch_distance
