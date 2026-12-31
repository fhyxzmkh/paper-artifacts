import V8Math.SearchPass
import V8Math.TreeWeightedDecoder
import V8Math.TreePath

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section
namespace Search

theorem list_hit_mass {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    (i : I) {A : Set ℝ} (mA : MeasurableSet A) :
    (listLaw I P).real ((Function.eval i) ⁻¹' A) = P.real A := by
  have hm := congrArg (fun M : Measure ℝ => (M A).toReal)
    (measurePreserving_eval (fun _ : I => P) i).map_eq
  have me : Measurable (Function.eval i : (I → ℝ) → ℝ) := measurable_pi_apply i
  rw [Measure.map_apply me mA] at hm
  exact hm

/-- Two or more hits have probability at most the ordered-pair union bound. -/
theorem multiple_hit_mass {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {A : Set ℝ} (mA : MeasurableSet A) :
    (listLaw I P).real {y | ∃ i j : I, i ≠ j ∧ y i ∈ A ∧ y j ∈ A} ≤
      (Fintype.card I:ℝ)^2*(P.real A)^2 := by
  classical
  let H := fun i : I => (fun y : I → ℝ => y i) ⁻¹' A
  let E := fun ij : I × I => if ij.1 = ij.2 then ∅ else H ij.1 ∩ H ij.2
  have he : {y | ∃ i j : I, i ≠ j ∧ y i ∈ A ∧ y j ∈ A} = ⋃ ij : I × I, E ij := by
    ext y
    constructor
    · rintro ⟨i,j,hij,hi,hj⟩
      exact mem_iUnion.mpr ⟨(i,j),by simpa only [E,ite_eq_right hij] using
        (show y ∈ H i ∩ H j from ⟨hi,hj⟩)⟩
    · intro hy
      obtain ⟨⟨i,j⟩,h⟩ := mem_iUnion.mp hy
      by_cases hij : i = j
      · simp [E,hij] at h
      · have h' : y ∈ H i ∩ H j := by simpa only [E,ite_eq_right hij] using h
        exact ⟨i,j,hij,h'.1,h'.2⟩
  have hI := iIndepFun_pi (μ:=fun _ : I => P) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hpair (ij : I × I) : (listLaw I P).real (E ij) ≤ (P.real A)^2 := by
    rcases ij with ⟨i,j⟩
    by_cases hij : i = j
    · simp [E,hij]
    · have h := (hI.indepFun hij).measure_inter_preimage_eq_mul A A mA mA
      have hp : (listLaw I P).real (H i ∩ H j) =
          (listLaw I P).real (H i)*(listLaw I P).real (H j) := by
        simpa only [H,id_eq,Measure.real_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal h
      rw [show E (i,j) = H i ∩ H j by simp only [E,ite_eq_right hij],hp,
        list_hit_mass i mA,list_hit_mass j mA,sq]
  rw [he]
  calc
    _ ≤ ∑ ij, (listLaw I P).real (E ij) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ij : I × I, (P.real A)^2 := Finset.sum_le_sum fun ij _ => hpair ij
    _ = _ := by simp [Fintype.card_prod,pow_two,mul_assoc]

theorem visitWeight_bounds {d : ℕ} (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) (z : Reports d) :
    0 ≤ visitWeight path q z ∧ visitWeight path q z ≤ (visitProbability path q)⁻¹ := by
  have h : 0 ≤ (visitProbability path q)⁻¹ :=
    inv_nonneg.mpr (visit_probability_pos path (fun j => (hq j).1)).le
  by_cases hz : z ∈ visitEvent path q
  · simpa only [visitWeight,indicator_of_mem hz] using And.intro h (le_refl _)
  · simpa only [visitWeight,indicator_of_notMem hz] using And.intro (le_refl (0:ℝ)) h

/-- One hit contributes its centered weight. In every block, bounded inverse
visitation and at most one hit per leaf give a deterministic cubic bound. -/
theorem count_error_abs_le {b d : ℕ} (path : Fin b → Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) (z : Reports d) (h : Fin b → Bool)
    {B : ℝ} (hB : 1 ≤ B) (hInv : ∀ i, (visitProbability (path i) q)⁻¹ ≤ B^2) :
    |∑ i, if h i then visitWeight (path i) q z-1 else 0| ≤ (b:ℝ)*B^2 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin b, B^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hB1 : 1 ≤ B^2 := by nlinarith only [hB,sq_nonneg (B-1)]
      have hi := visitWeight_bounds (path i) hq z
      by_cases hhit : h i = true
      · simp only [hhit,ite_true,abs_le]
        constructor <;> linarith only [hi.1,hi.2,hInv i,hB1]
      · rw [ite_eq_right hhit,abs_zero]
        positivity
    _ = _ := by simp

end Search
end
end V8.RealModel

