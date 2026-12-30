import Mathlib.LinearAlgebra.Lagrange
import Paper.Cube

set_option autoImplicit false

open Polynomial

namespace Paper

variable {ι : Type*} [DecidableEq ι]

noncomputable def repairedLayerMass (grid nodes : Finset ι) (x f clipped : ι → ℝ) (i : ι) : ℝ :=
  clipped i + if i ∈ nodes then
    ∑ j ∈ grid, (f j - clipped j) * (Lagrange.basis nodes x i).eval (x j)
  else 0

theorem lagrange_eval_sum (nodes : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x nodes)
    (p : ℝ[X]) (hp : p.degree < nodes.card) (v : ℝ) :
    ∑ i ∈ nodes, p.eval (x i) * (Lagrange.basis nodes x i).eval v = p.eval v := by
  conv_rhs => rw [Lagrange.eq_interpolate hx hp]
  rw [Lagrange.interpolate_apply]
  change _ = evalRingHom v (∑ i ∈ nodes, C (p.eval (x i)) * Lagrange.basis nodes x i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = eval v (C (p.eval (x i)) * Lagrange.basis nodes x i)
  rw [eval_mul, eval_C]

theorem repairedLayerMass_preserves_polynomials
    (grid nodes : Finset ι) (x f clipped : ι → ℝ) (hsub : nodes ⊆ grid) (hx : Set.InjOn x nodes)
    (p : ℝ[X]) (hp : p.degree < nodes.card) :
    ∑ i ∈ grid, repairedLayerMass grid nodes x f clipped i * p.eval (x i) =
      ∑ i ∈ grid, f i * p.eval (x i) := by
  classical
  have hfilter : grid.filter (fun i => i ∈ nodes) = nodes := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩⟩
  calc
    _ = (∑ i ∈ grid, clipped i * p.eval (x i)) +
        ∑ i ∈ nodes, ∑ j ∈ grid, (f j - clipped j) *
          ((Lagrange.basis nodes x i).eval (x j) * p.eval (x i)) := by
      simp only [repairedLayerMass, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        ← Finset.sum_filter, hfilter, Finset.sum_mul, mul_assoc]
    _ = (∑ i ∈ grid, clipped i * p.eval (x i)) +
        ∑ j ∈ grid, (f j - clipped j) * p.eval (x j) := by
      rw [Finset.sum_comm (s := nodes) (t := grid)]
      simp only [← Finset.mul_sum, mul_comm ((Lagrange.basis nodes x _).eval (x _)) (p.eval (x _)),
        lagrange_eval_sum nodes x hx p hp]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ← add_mul, add_sub_cancel]

theorem density_sq_residual_bound {T : ℕ} (f g : Row T → ℝ) (B : ℝ)
    (hB : ∀ u, |f u - g u| ≤ B) :
    uniformMean (fun u => (f u - g u) ^ 2) ≤
      B * uniformMean (fun u => |f u - g u|) := by
  have hs : ∑ u, (f u - g u) ^ 2 ≤ ∑ u, B * |f u - g u| := by
    apply Finset.sum_le_sum
    intro u _
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (hB u) (abs_nonneg _)
  unfold uniformMean
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

end Paper