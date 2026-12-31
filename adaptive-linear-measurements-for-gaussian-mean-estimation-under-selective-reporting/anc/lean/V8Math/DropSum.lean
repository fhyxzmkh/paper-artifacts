import V8Math.DropCovariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}

def dropSum (B : κ → Option ι → ℝ) (x : κ → ℝ) := ∑ i, columnDrop B (some i) x^2

theorem dropSum_nonneg (B : κ → Option ι → ℝ) (x : κ → ℝ) : 0 ≤ dropSum B x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dropSum_lp (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    MemLp (dropSum B) 2 (gaussianRows κ) :=
  memLp_finsetSum _ (fun i _ => columnDrop_square_lp (hl i))

theorem drop_total_mean (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19) :
    ∑ i, dropMean (leverage B (some i)) ≤ 19*0.62/2 := by
  calc
    _ ≤ ∑ i, (0.62/2)*leverage B (some i) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := leverage_nonneg B (some i)
      have h := (dropMean_bound ⟨hi,hl i⟩).2
      nlinarith [hl i]
    _ ≤ _ := by rw [← Finset.mul_sum];unfold reportTrace at hr;linarith

theorem dropSum_second (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19) :
    (∫ x, dropSum B x ^ 2 ∂gaussianRows κ) ≤ (19*0.62/2)^2+19*0.62 := by
  let g := fun i x => columnDrop B (some i) x^2
  let m := fun i => dropMean (leverage B (some i))
  have he (x) : dropSum B x ^ 2 = ∑ i, ∑ j, g i x*g j x := by
    simp only [dropSum,g,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i j) : Integrable (fun x => g i x*g j x) (gaussianRows κ) :=
    (columnDrop_square_lp (hl i)).integrable_mul (columnDrop_square_lp (hl j))
  have hj (i) : Integrable (fun x => ∑ j, g i x*g j x) (gaussianRows κ) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hm : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ =>
    (dropMean_bound ⟨leverage_nonneg _ _,hl i⟩).1
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hj i)]
  calc
    _ ≤ ∑ i, ∑ j, (m i*m j + 0.62*gramEntry B (some i) (some j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      exact Finset.sum_le_sum (fun j _ => columnDrop_cross (hl i) (hl j))
    _ = (∑ i, m i)^2 + 0.62*(∑ i, ∑ j, gramEntry B (some i) (some j)^2) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← sq]
    _ ≤ _ := add_le_add (pow_le_pow_left₀ hm (drop_total_mean hl hr) 2)
      ((mul_le_mul_of_nonneg_left ((gram_report_energy ho).trans hr)
        (by norm_num : (0:ℝ) ≤ 0.62)).trans_eq (mul_comm _ _))

end
end V8.RealModel
