import SpectralExcess
import RowAreas
import Probes
open Matrix MeasureTheory Real Finset
namespace Polar
noncomputable section

lemma floor_product {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    floorK t * (1 - max (x-2) 0 - max (y-2) 0) ≤
      t^2 * ((1/(t^2+x^2)) * (1/(t^2+y^2))) := by
  let a := 1/(t^2+x^2)
  let b := 1/(t^2+y^2)
  let c := 1/(t^2+4)
  let u := max (x-2) 0
  let v := max (y-2) 0
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have hc : 0 ≤ c := by unfold c;positivity
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have h1 : c-a ≤ c*u := (le_max_left _ _).trans (floor_deficit ht hx)
  have h2 : c-b ≤ c*v := (le_max_left _ _).trans (floor_deficit ht hy)
  have he : floorK t = t^2*(c*c) := by unfold floorK c; field_simp
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases h : 0 ≤ c - c*u
  · linarith only [mul_le_mul_of_nonneg_right h1 hb,
      mul_le_mul_of_nonneg_left h2 h,mul_nonneg (mul_nonneg (sq_nonneg c) hu) hv]
  · linarith only [mul_nonneg ha hb, mul_nonneg (sq_nonneg c) hv,
      mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h)]

variable {I : Type*} [Fintype I]
/-- W is the aggregate squared coefficient at a pair of singular directions
over the missing basis. Its row and column caps follow from Bessel. -/
theorem weighted_floor {t : ℝ} (ht : 0 < t)
    (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (W : I → I → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    {p : ℝ} (row : ∀ i, ∑ j, W i j ≤ p) (col : ∀ j, ∑ i, W i j ≤ p) :
    floorK t * ((∑ i, ∑ j, W i j) -
      p*((∑ i, max (x i-2) 0)+(∑ j, max (y j-2) 0))) ≤
    ∑ i, ∑ j, t^2*((1/(t^2+x i^2))*(1/(t^2+y j^2)))*W i j := by
  let u := fun i => max (x i-2) 0
  let v := fun j => max (y j-2) 0
  have r : (∑ i, ∑ j, u i * W i j) ≤ p * ∑ i, u i := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (row i) (le_max_right _ _)
  have c : (∑ i, ∑ j, v j * W i j) ≤ p * ∑ j, v j := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [← Finset.mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (col j) (le_max_right _ _)
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_right (floor_product ht (hx i) (hy j)) (hw i j)
  refine le_trans ?_ h
  have e (i j : I) : floorK t * (1 - u i - v j) * W i j =
      floorK t * (W i j - u i*W i j - v j*W i j) := by ring
  change _ ≤ ∑ i, ∑ j, floorK t * (1 - u i - v j) * W i j
  simp only [e,← Finset.mul_sum,sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by unfold floorK; positivity)
  change _ - p*((∑ i, u i)+(∑ j,v j)) ≤ _
  simp only [← Finset.mul_sum] at r
  linarith only [r,c]

variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq I]

/-- Work in the left and right singular bases. The measured family is
rank one. No rank restriction is imposed on the complementary basis. -/
theorem rank_frame_floor {t : ℝ} (ht : 0 < t)
    (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (u v : K → I → ℝ) (J : L → I → I → ℝ) (F : I → I → ℝ)
    (complete : ∀ i b j a,
      (∑ k, atom (u k) (v k) i b * atom (u k) (v k) j a) +
        (∑ l, J l i b * J l j a) =
        if i = j then (if b = a then (1:ℝ) else 0) else 0)
    (unit : ∀ l, (∑ i, ∑ j, J l i j ^2) = 1)
    (fluxBound : (∑ i, ∑ j, F i j^2) ≤ (Fintype.card I:ℝ)/(4*t^2)) :
    floorK t * ((Fintype.card L:ℝ) - (Fintype.card I:ℝ) *
      ((∑ i, max (x i-2) 0)+(∑ j, max (y j-2) 0))) - (Fintype.card I:ℝ)/(4*t^2) ≤
    ∑ l, ((∑ i, ∑ j, t^2*((1/(t^2+x i^2))*(1/(t^2+y j^2)))*J l i j^2) -
      traceTerm F (J l)) := by
  let W := fun i j => ∑ l, J l i j ^2
  have hw (i j) : 0 ≤ W i j := sum_nonneg fun _ _ => sq_nonneg _
  have le (i j) : W i j ≤ 1 := by
    have h := complete i j i j
    simp only [ite_true,← sq] at h
    rw [← h]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have r (i) : ∑ j, W i j ≤ (Fintype.card I:ℝ) := by
    simpa using Finset.sum_le_sum (s:=univ) (fun j _ => le i j)
  have c (j) : ∑ i, W i j ≤ (Fintype.card I:ℝ) := by
    simpa using Finset.sum_le_sum (s:=univ) (fun i _ => le i j)
  have regroup (f : I → I → ℝ) :
      (∑ i, ∑ j, f i j * W i j) = ∑ l, ∑ i, ∑ j, f i j * J l i j^2 := by
    unfold W
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun l i => ∑ j, f i j * J l i j^2)]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have count : (∑ i, ∑ j, W i j) = Fintype.card L := by
    simpa [unit] using regroup (fun _ _ => 1)
  have h := weighted_floor ht x y hx hy W hw r c
  rw [count,regroup] at h
  rw [sum_sub_distrib]
  exact sub_le_sub h ((missing_trace F u v J complete).trans fluxBound)

end
end Polar

#print axioms Polar.floor_product
#print axioms Polar.weighted_floor
#print axioms Polar.rank_frame_floor
