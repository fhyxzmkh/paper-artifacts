import Exchange
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Finset
noncomputable section
namespace Dropout
variable {α : Type} [Fintype α] [DecidableEq α]
local notation "P" => Equiv.Perm α

/-- Each fixed identity gets a uniform slot. Double counting keeps the
    permutation cardinal as a factor, with no factorial manipulations. -/
theorem slot_uniform (i : α) (g : α → ℝ) :
    (Fintype.card α:ℝ)*(∑ σ : P, g (σ i)) =
      (Fintype.card P:ℝ)*(∑ j, g j) := by
  have he (j : α) : (∑ σ : P, g (σ i)) = ∑ σ : P, g (σ j) :=
    by simpa using exchange_uniform (fun _ => g) i j
  calc
    _ = ∑ _j : α, ∑ σ : P, g (σ i) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ j : α, ∑ σ : P, g (σ j) := sum_congr rfl fun j _ => he j
    _ = ∑ _σ : P, ∑ j, g j := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => Equiv.sum_comp σ g
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def slotCount (z : α → ℤ) (k : ℤ) := ∑ j, if z j ≤ k then (1:ℝ) else 0

theorem count_permutation (S : Finset α) (hS : S.Nonempty) (z c : α → ℤ) :
    fixedFraction S z c = (∑ i ∈ S, slotCount z (c i)) /
      ((Fintype.card α:ℝ)*S.card) := by
  have hp : 0 < (Fintype.card P:ℝ) := by positivity
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hn : 0 < (Fintype.card α:ℝ) :=
    hs.trans_le (by exact_mod_cast card_le_univ S)
  have hh : (Fintype.card α:ℝ)*(∑ σ : P, (votes S z c σ : ℝ)) =
      (Fintype.card P:ℝ)*(∑ i ∈ S, slotCount z (c i)) := by
    unfold votes hits
    simp only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl fun i _ =>
      slot_uniform i (fun j => if z j ≤ c i then 1 else 0)
  unfold fixedFraction
  field_simp
  linarith

variable {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]

/-- The sole numerical phase input is the mean number of full-grid
    thresholds below each value. No joint independence across clients. -/
theorem midpoint_bias_integral (S : Finset α) (hS : S.Nonempty) (z : α → ℤ)
    (hz : Function.Injective z) (cut : U → α → ℤ) (x : α → ℝ)
    (hm : Integrable (fun u => fixedMidpoint S z (cut u)) μ)
    (hc : ∀ i ∈ S, Integrable (fun u => slotCount z (cut u i)) μ)
    (hx : ∀ i ∈ S, (∫ u, slotCount z (cut u i) ∂μ) = Fintype.card α*x i) :
    |(∫ u, fixedMidpoint S z (cut u) ∂μ) - (∑ i ∈ S, x i)/S.card| ≤
      (1-(S.card:ℝ)/Fintype.card α)/(2*S.card) := by
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hn : 0 < (Fintype.card α:ℝ) :=
    hs.trans_le (by exact_mod_cast card_le_univ S)
  let f := fun u => (∑ i ∈ S, slotCount z (cut u i))/((Fintype.card α:ℝ)*S.card)
  have hf : Integrable f μ :=
    (integrable_finsetSum _ hc).div_const _
  have hmean : (∫ u, f u ∂μ) = (∑ i ∈ S, x i)/S.card := by
    unfold f
    rw [integral_div,integral_finsetSum S hc,sum_congr rfl hx,← mul_sum]
    field_simp
  have h := hm.sub hf
  rw [← hmean,← integral_sub' hm hf, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hp := integral_mono h.norm
    (integrable_const ((1-(S.card:ℝ)/Fintype.card α)/(2*S.card)))
    (fun u => by
      have h0 := fixed_bias S hS z (cut u) hz
      rw [count_permutation S hS, ← Real.norm_eq_abs] at h0
      exact h0)
  simpa using hp

end Dropout

#print axioms Dropout.slot_uniform
#print axioms Dropout.count_permutation
#print axioms Dropout.midpoint_bias_integral
