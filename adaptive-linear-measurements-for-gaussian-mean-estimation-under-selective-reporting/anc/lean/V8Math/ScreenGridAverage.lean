import V8Math.ScreenGridDiagonal
import V8Math.OrderLinear

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

private theorem total_below {n : ℕ} (k : ℕ) (a : ℝ) (y : Reports n) :
    Ranks.total k (fun x => if x < a then (1:ℝ) else 0) y = (min k (Ranks.below y a):ℕ) := by
  let z := min k (Ranks.below y a)
  have hz : z ≤ n := by
    apply (min_le_right _ _).trans
    calc
      Ranks.below y a ≤ ∑ _i : Fin n, (1:ℕ) :=
        Finset.sum_le_sum (fun i _ => by split <;> decide)
      _ = n := by simp
  have he (i : Fin n) : Ranks.entry k i * (if Ranks.order i y < a then (1:ℝ) else 0) =
      if i.val < z then 1 else 0 := by
    simp only [Ranks.entry,Ranks.order_lt]
    by_cases hk : i.val < k <;> by_cases ha : i.val < Ranks.below y a <;>
      simp [z,hk,ha,lt_min_iff]
  simp only [Ranks.total,he,Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hz]
  rfl

def gridProfile {ι : Type} [Fintype ι] (a b v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, v i*(if x ∈ Ico (a i) (b i) then 1 else 0)

theorem gridProfile_average {ι : Type} [Fintype ι] {n : ℕ} (k : ℕ)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (v : ι → ℝ) (y : Reports n) :
    Ranks.average k (gridProfile a b v) y =
      (∑ i, v i*cappedCellCount k (a i) (b i) y)/k := by
  have hI (i : ι) (x : ℝ) :
      (if x ∈ Ico (a i) (b i) then (1:ℝ) else 0) =
        (if x < b i then 1 else 0)-(if x < a i then 1 else 0) := by
    by_cases ha : x < a i
    · simp [ha,ha.trans_le (hab i),mem_Ico,not_le.mpr ha]
    · simp [ha,mem_Ico,le_of_not_gt ha]
  unfold Ranks.average Ranks.total gridProfile
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_left_comm (Ranks.entry k _) (v i),← Finset.mul_sum,hI,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ j : Fin n, Ranks.entry k j*(if Ranks.order j y < b i then (1:ℝ) else 0)) =
    Ranks.total k (fun x => if x < b i then (1:ℝ) else 0) y from rfl,
    show (∑ j : Fin n, Ranks.entry k j*(if Ranks.order j y < a i then (1:ℝ) else 0)) =
    Ranks.total k (fun x => if x < a i then (1:ℝ) else 0) y from rfl,
    total_below,total_below]
  exact (mul_sub _ _ _).symm

theorem gridProfile_mean {ι : Type} [Fintype ι] (n k : ℕ)
    {a b : ι → ℝ} (hA : ∀ i, a i ∈ Icc 0 1) (hB : ∀ i, b i ∈ Icc 0 1)
    (hAB : ∀ i, a i ≤ b i) (v : ι → ℝ) :
    (∫ y : Reports n, Ranks.average k (gridProfile a b v) y ∂uniformSample n) =
      (∑ i, v i*(cappedMoment n k 1 (b i)-cappedMoment n k 1 (a i)))/k := by
  simp_rw [gridProfile_average k hAB]
  rw [integral_div,integral_finsetSum _ (fun i _ => (cappedCellCount_integrable k (a i) (b i)).const_mul (v i))]
  simp only [integral_const_mul,cappedCellCount_integral (hA _) (hB _)]

theorem gridProfile_secondMoment {ι : Type} [Fintype ι] (n k : ℕ)
    {a b : ι → ℝ} (hAB : ∀ i, a i ≤ b i) (v : ι → ℝ) :
    (∫ y : Reports n, (Ranks.average k (gridProfile a b v) y)^2 ∂uniformSample n) =
      (∑ i, ∑ j, v i*v j*(∫ y : Reports n, cappedCellCount k (a i) (b i) y *
        cappedCellCount k (a j) (b j) y ∂uniformSample n))/(k:ℝ)^2 := by
  let C (i : ι) := cappedCellCount (n:=n) k (a i) (b i)
  let M (i j : ι) (y : Reports n) := (v i*v j)*(C i y*C j y)
  have hM (i j : ι) : Integrable (M i j) (uniformSample n) :=
    (cappedCellCount_product_integrable k (a i) (b i) (a j) (b j)).const_mul (v i*v j)
  have he (y : Reports n) : (Ranks.average k (gridProfile a b v) y)^2 =
      (∑ i, ∑ j, M i j y)/(k:ℝ)^2 := by
    rw [gridProfile_average k hAB,div_pow,pow_two (∑ i, v i*cappedCellCount k (a i) (b i) y)]
    simp only [Finset.sum_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold M C
    ring
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hM i j))]
  simp only [integral_finsetSum _ (fun j _ => hM _ j),M,C,integral_const_mul]

end ScreenGrid
end
end V8.RealModel