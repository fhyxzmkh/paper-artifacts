import V8Math.PathSpatial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I]

def colScore (j : I) (d : I → ℝ) (s ρ v : ℝ → ℝ) (x : I → ℝ) :=
  -(d j*s (x j)) + ∑ i ∈ Finset.univ.erase j, d i*(ρ (x i)*v (x j))

omit [Fintype I] in
theorem col_zero (j : I) (d : I → ℝ) (p v : ℝ → ℝ) (i : I) (x : I → ℝ) :
    colFlow j d p v i 0 (x i) = proxyLeaf j v i (x i)*p (x i) := by
  simp only [colFlow,pathShift,colProfile,proxyLeaf,zero_mul,add_zero]
  split <;> simp

theorem col_remove (j i : I) (v : ℝ → ℝ) (x : I → ℝ) :
    ∏ k ∈ Finset.univ.erase i, proxyLeaf j v k (x k) = if i = j then 1 else v (x j) := by
  simp [proxyLeaf,eq_comm]

theorem col_slope_term (j i : I) (d : I → ℝ) (p s ρ v : ℝ → ℝ) (x : I → ℝ) :
    (∏ k ∈ Finset.univ.erase i, colFlow j d p v k 0 (x k))*colRate j d p s ρ i (x i) =
    (if i = j then -(d j*s (x j)) else d i*(ρ (x i)*v (x j)))*iidPDF I p x := by
  simp only [col_zero,Finset.prod_mul_distrib,col_remove,colRate]
  rw [iidPDF,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  split
  · subst i; ring
  ring

theorem col_slope (j : I) (d : I → ℝ) (p s ρ v : ℝ → ℝ) (x : I → ℝ) :
    pathSlope (colFlow j d p v) (colRate j d p s ρ) 0 x = colScore j d s ρ v x*iidPDF I p x := by
  simp only [pathSlope,col_slope_term,← Finset.sum_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),ite_eq_left rfl,colScore]
  congr 2
  exact Finset.sum_congr rfl fun _ hi => ite_eq_right (Finset.mem_erase.mp hi).1

end
end V8.RealModel
