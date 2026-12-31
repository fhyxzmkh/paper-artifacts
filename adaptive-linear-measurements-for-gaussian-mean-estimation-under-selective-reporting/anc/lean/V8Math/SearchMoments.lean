import V8Math.SearchVisit

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 170000

namespace V8.RealModel
noncomputable section
namespace Search

variable {d : ℕ}

theorem visit_weight_image (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) (F : ℝ → ℝ) :
    (∫ z, F (visitWeight path q z) ∂uniformSample d) =
      visitProbability path q * F ((visitProbability path q)⁻¹) +
      (1-visitProbability path q)*F 0 := by
  let E := visitEvent path q
  let mass := visitProbability path q
  have hE : MeasurableSet E := visitEvent_meas path q
  have he : (fun z => F (visitWeight path q z)) =
      fun z => E.indicator (fun _ => F (mass⁻¹)-F 0) z + F 0 := by
    funext z
    by_cases hz : z ∈ E
    · unfold visitWeight
      rw [indicator_of_mem hz,indicator_of_mem hz,sub_add_cancel]
    · unfold visitWeight
      rw [indicator_of_notMem hz,indicator_of_notMem hz,zero_add]
  rw [he,integral_add ((integrable_const _).indicator hE) (integrable_const _),
    integral_indicator hE,setIntegral_const,integral_const,probReal_univ,smul_eq_mul,one_smul]
  have hprob : (uniformSample d).real E = mass := visit_probability path (fun j => ⟨(hq j).1.le,(hq j).2⟩)
  rw [hprob]
  change mass*(F (mass⁻¹)-F 0)+F 0 = mass*F (mass⁻¹)+(1-mass)*F 0
  ring

theorem visit_weight_second (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    (∫ z, (visitWeight path q z-1)^2 ∂uniformSample d) = (visitProbability path q)⁻¹-1 := by
  rw [visit_weight_image path hq (fun x => (x-1)^2)]
  have hp := visit_probability_pos path (fun j => (hq j).1)
  field_simp [hp.ne']
  ring

theorem visit_weight_centered_moments (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    let mass := visitProbability path q
    let M := if mass < 1 then 2*(mass⁻¹)^3 else 0
    (∫ z, (visitWeight path q z-1)^2 ∂uniformSample d) ≤ M ∧
      (∫ z, (visitWeight path q z-1)^4 ∂uniformSample d) ≤ M := by
  intro mass M
  have hp : 0 < mass := visit_probability_pos path (fun j => (hq j).1)
  have hpu : mass ≤ 1 := by
    dsimp [mass,visitProbability]
    rw [← Finset.prod_const_one (s:=path)]
    gcongr
    · exact fun j _ => (hq j).1.le
    · exact (hq _).2
  have hInv : 1 ≤ mass⁻¹ := by simpa using (one_le_div hp).mpr hpu
  rw [visit_weight_second path hq,visit_weight_image path hq (fun x => (x-1)^4)]
  change mass⁻¹-1 ≤ M ∧ mass*(mass⁻¹-1)^4+(1-mass)*(0-1)^4 ≤ M
  by_cases hlt : mass < 1
  · have h1 : mass⁻¹ ≤ (mass⁻¹)^3 := by
      calc
        _ = (mass⁻¹)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hInv (by norm_num)
    have h2 : (mass⁻¹-1)^4 ≤ (mass⁻¹)^4 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hInv) (sub_le_self _ zero_le_one) _
    have h3 : mass*(mass⁻¹)^4 = (mass⁻¹)^3 := by field_simp [hp.ne']
    have h4 : mass*(mass⁻¹-1)^4 ≤ (mass⁻¹)^3 := (mul_le_mul_of_nonneg_left h2 hp.le).trans_eq h3
    have h5 : 1 ≤ (mass⁻¹)^3 := hInv.trans h1
    rw [show ((0:ℝ)-1)^4 = 1 by norm_num,mul_one]
    dsimp only [M]
    rw [ite_eq_left hlt]
    exact ⟨by linarith only [h1,h5],by linarith only [h4,h5,hp.le]⟩
  · have heq : mass = 1 := le_antisymm hpu (not_lt.mp hlt)
    simp [M,heq]

end Search
end
end V8.RealModel

