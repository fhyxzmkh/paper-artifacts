import TrimFirst
import BatchMean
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

lemma neg_copy {f : E → ℝ} (h : Integrable f γ) :
    Integrable (fun x => f (-x)) γ ∧ (∫ x, f (-x) ∂γ) = ∫ x, f x ∂γ := by
  let L := LinearIsometryEquiv.neg ℝ (E:=E)
  have e : MeasurePreserving L γ γ := ⟨L.continuous.measurable,stdGaussian_map L⟩
  refine ⟨(e.integrable_comp h.aestronglyMeasurable).mpr h,?_⟩
  have ha : AEStronglyMeasurable f ((γ).map L) := by rw [e.map_eq]; exact h.aestronglyMeasurable
  have he := integral_map e.measurable.aemeasurable ha
  rw [e.map_eq] at he
  exact he.symm

def evenCost (p : ℝ) (g : E → ℝ) (x : E) :=
  (closeCost p (g x) + closeCost p (g (-x)))/2

lemma even_mean {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    {g : E → ℝ} (hg : Integrable g γ) (ng : ∀ x, 0 ≤ g x)
    (avg : (∫ x, g x ∂γ) ≤ p*d^2) :
    Integrable (evenCost p g) γ ∧ (∫ x, evenCost p g x ∂γ) ≤ p*(d*(d+2)) := by
  let f (x : E) := closeCost p (g x)
  obtain ⟨i,h⟩ := sqrt_mean hg ng
  have hf : Integrable f γ := hg.add (i.const_mul (2*√p))
  obtain ⟨a,b⟩ := neg_copy hf
  have he : (∫ x, f x ∂γ) ≤ p*(d*(d+2)) := by
    unfold f closeCost
    rw [integral_add hg (i.const_mul _),integral_const_mul]
    have hl := h.trans (sqrt_le_sqrt avg)
    rw [sqrt_mul hp.le,sqrt_sq hd] at hl
    have H := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*√p)
    linarith only [H,avg,congrArg (fun r => r*d) (sq_sqrt hp.le)]
  refine ⟨(hf.add a).div_const _,?_⟩
  change (∫ x, (f x+f (-x))/2 ∂γ) ≤ _
  rw [integral_div,integral_add hf a,b]
  linarith

/-- Shifted Gaussian obstruction without auxiliary trimming data. A pointwise
orthogonal witness suffices. No measurability of the chosen witness is required. -/
theorem one_batch (H : E →ₗ[ℝ] Mat) (A : Mat)
    {p z d : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (hz : 0 ≤ z) (op : ∀ x, fsq (H x) ≤ z*‖x‖^2)
    (hd : 0 ≤ d) (massCap : (∫ x, fsq (H x) ∂γ) ≤ p)
    {g : E → ℝ} (hg : Integrable g γ) (near : ∀ x, nearFrame (A+H x) (g x))
    (avg : (∫ x, g x ∂γ) ≤ p*d^2) :
    (∫ x, fsq (H x) ∂γ)/p ≤ 25/4 * quarter d + √z := by
  have ng (x : E) : 0 ≤ g x := by
    obtain ⟨O,_,_,h⟩ := near x
    exact (fsq_pos _).trans h
  obtain ⟨hi,hb⟩ := even_mean hp hd hg ng avg
  rw [(fsq_mean H).2] at massCap ⊢
  apply tested_obstruction H A hp dim hz op hd massCap hi hb
  intro x
  have a := near x
  have b := near (-x)
  rw [map_neg,← sub_eq_add_neg] at b
  have c := a.flip
  have e := b.flip
  rw [transpose_add] at c
  rw [transpose_sub] at e
  unfold evenCost
  rw [← dim]
  exact ⟨tested_of_near a b,tested_of_near c e⟩

end
end Polar

#print axioms Polar.neg_copy
#print axioms Polar.even_mean
#print axioms Polar.one_batch
