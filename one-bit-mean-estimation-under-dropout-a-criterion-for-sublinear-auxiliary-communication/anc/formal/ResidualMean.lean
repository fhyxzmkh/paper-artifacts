import ResidualTest
import Signal
open MeasureTheory Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {K C b : ℝ} {F : ℕ}

/-- The environment records the chosen column, width, location, roster
    and array before the independent uniform step index is drawn. -/
structure WindowBatch (μ : Measure Ω) (K C b : ℝ) (F : ℕ) where
  k : Ω → ℝ
  δ : Ω → ℝ
  m : Ω → ℝ
  step : Ω → ℕ → ℝ
  slice : ∀ x j, CountSlice (k x) (δ x) (step x j) C b
  hK : 0 < K
  hC : 0 ≤ C
  hF : 0 < F
  hk : ∀ x, 0 < k x ∧ k x ≤ K
  hd : ∀ x, 0 < δ x ∧ δ x < 1/2
  ht : ∀ x j, 0 < step x j
  dyadic : ∀ x j, step x j ^ 2 = (δ x)^2/4^j
  sameCount : ∀ x j, ((slice x j).xs.length:ℝ) = m x
  im : Integrable m μ
  first : (∫ x, m x ∂μ) ≤ 2*K
  ir : Integrable (fun x => ∑ j ∈ range F, residualMass (slice x j)) μ

def residualBudget (K C b : ℝ) (F : ℕ) := 6*stepConstant K C b*K/F

theorem step_sum (w : WindowBatch μ K C b F) (x : Ω) :
    (∑ j ∈ range F, residualMass (w.slice x j)) ≤
      3*stepConstant K C b * w.m x := by
  have hm : 0 ≤ w.m x := by rw [← w.sameCount x 0]; positivity
  have hK := w.hK
  have hc : 0 ≤ stepConstant K C b := by unfold stepConstant; positivity
  have h0 : 0 < (w.δ x)^2 := sq_pos_of_pos (w.hd x).1
  have le : stepConstant (w.k x) C b ≤ stepConstant K C b :=
    max_le_max (mul_le_mul_of_nonneg_right (w.hk x).2 (sq_nonneg C)) le_rfl
  calc
    _ ≤ ∑ j ∈ range F, stepConstant K C b *
            min ((w.m x)^2*((w.δ x)^2/4^j)) (1/((w.δ x)^2/4^j)) := by
      apply sum_le_sum
      intro j _
      have hh := mass_min (w.slice x j) (w.hk x).1 (w.hd x).1 (w.hd x).2 (w.ht x j) w.hC
      rw [w.sameCount,w.dyadic] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right le (by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left (dyadic_bound (w.m x) _ hm h0 F) hc
      linarith

theorem residual_average (w : WindowBatch μ K C b F) :
    (∫ x, ∑ j ∈ range F, residualMass (w.slice x j) ∂μ) / F ≤
      residualBudget K C b F := by
  have hK := w.hK
  have hc : 0 ≤ stepConstant K C b := by unfold stepConstant; positivity
  have h := integral_mono w.ir (w.im.const_mul (3*stepConstant K C b)) (step_sum w)
  rw [integral_const_mul] at h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left w.first hc]

/-- The reference half has zero test. The projection identity is the
    disintegration of E[Z^2] over environments and the uniform step. -/
theorem projected_energy {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (Z : Ξ → ℝ) (w : WindowBatch μ K C b F)
    (iz : Integrable (fun x => (Z x)^2) ν)
    (dis : (∫ x, (Z x)^2 ∂ν) =
       ((∫ x, ∑ j ∈ range F, residualMass (w.slice x j) ∂μ)/F)/2) :
    Energy ν Z (residualBudget K C b F / 2) :=
  ⟨iz,dis.le.trans (div_le_div_of_nonneg_right (residual_average w) (by norm_num))⟩

end Dropout

#print axioms Dropout.step_sum
#print axioms Dropout.residual_average
#print axioms Dropout.projected_energy
