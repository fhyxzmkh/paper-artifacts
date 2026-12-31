import V8Math.ProjectedOff
import V8Math.ProxyVariance

open MeasureTheory Set
open scoped Real Classical
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

/-- The variance bound for a sum of the off-diagonal velocity terms over any coordinate set. -/
theorem projected_off_subset_second {I J : Type} [Fintype I] [Fintype J]
    {B : J → I → ℝ} (ho : OrthoRows B) {P : Measure ℝ} [IsProbabilityMeasure P]
    {v : ℝ → ℝ} (hv : CenterTerm P v) (A : Finset I) :
    (∫ x, (∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, gramEntry B i j * v (x j))^2
      ∂repetitions I P) ≤ A.card * (∫ y, v y^2 ∂P) := by
  let w : I → ℝ := fun i => if i ∈ A then 1 else 0
  let c : I → ℝ := fun j => ∑ i ∈ Finset.univ.erase j, gramEntry B j i * w i
  have ha (g : I → ℝ) : (∑ i ∈ A, g i) = ∑ i, w i * g i := by
    have hfilter : Finset.univ.filter (fun i => i ∈ A) = A := by
      ext i
      simp
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ A), g i := by rw [hfilter]
      _ = _ := by rw [Finset.sum_filter]; simp only [w, ite_mul, one_mul, zero_mul]
  have he (x : I → ℝ) : (∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, gramEntry B i j * v (x j)) =
      proxyDiagonal (fun i _ => c i) v x := by
    rw [ha]
    simp only [Finset.mul_sum]
    rw [← off_comm (fun i j => w i * (gramEntry B i j * v (x j)))]
    simp only [proxyDiagonal, c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [gram_symm B i j]
    ring
  have hw : vectorEnergy w = A.card := by
    rw [vectorEnergy_eq]
    calc
      _ = ∑ i, w i * 1 := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i ∈ A <;> simp [w, hi]
      _ = ∑ i ∈ A, (1:ℝ) := (ha _).symm
      _ = _ := by simp
  have h := projected_off_contract ho w
  rw [hw, vectorEnergy_eq] at h
  simp_rw [he]
  rw [proxy_diag_second _ hv]
  exact mul_le_mul_of_nonneg_right h (integral_nonneg fun y => sq_nonneg (v y))

end
end V8.RealModel
