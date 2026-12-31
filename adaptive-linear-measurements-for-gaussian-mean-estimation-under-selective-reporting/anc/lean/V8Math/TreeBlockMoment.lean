import V8Math.SearchHits
import V8Math.SearchJoint

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section
namespace Search

attribute [local instance] Classical.propDecidable

def blockCountError {b d : ℕ} (path : Fin b → Finset (Fin d))
    (q : Reports b → Fin d → ℝ) (A : Set ℝ) (y : Reports b) (u : Reports d) : ℝ := by
  classical
  exact ∑ i, if y i ∈ A then visitWeight (path i) (q y) u-1 else 0

theorem blockCountError_meas {b d : ℕ} (path : Fin b → Finset (Fin d))
    {q : Reports b → Fin d → ℝ} (mq : ∀ j, Measurable (fun y => q y j)) {A : Set ℝ}
    (mA : MeasurableSet A) : Measurable (fun z : Reports b × Reports d => blockCountError path q A z.1 z.2) := by
  classical
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((visitWeight_prod_meas (path i) mq).sub_const 1).ite
    (((measurable_pi_apply i).comp measurable_fst) mA) measurable_const

private theorem blockCountError_abs_le {b d : ℕ} (hb : 0 < b)
    (path : Fin b → Finset (Fin d)) {q : Reports b → Fin d → ℝ}
    (hq : ∀ y j, q y j ∈ Ioc (0:ℝ) 1)
    (hInv : ∀ y i, (visitProbability (path i) (q y))⁻¹ ≤ (b:ℝ)^2)
    (A : Set ℝ) (y : Reports b) (u : Reports d) :
    |blockCountError path q A y u| ≤ (b:ℝ)^3 := by
  classical
  have hB : (1:ℝ) ≤ b := by exact_mod_cast hb
  simpa [blockCountError,pow_succ,mul_comm] using
    count_error_abs_le path (hq y) u (fun i => decide (y i ∈ A)) hB (hInv y)

theorem blockCountError_mean {b d : ℕ} (path : Fin b → Finset (Fin d))
    {q : Reports b → Fin d → ℝ} (hq : ∀ y j, q y j ∈ Ioc (0:ℝ) 1) (A : Set ℝ)
    (y : Reports b) :
    (∫ u, blockCountError path q A y u ∂uniformSample d) = 0 := by
  classical
  let hit := fun i : Fin b => if y i ∈ A then (1:ℝ) else 0
  have he (u : Reports d) : blockCountError path q A y u =
      (∑ i, hit i*visitWeight (path i) (q y) u) - ∑ i, hit i := by
    unfold blockCountError
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y i ∈ A <;> simp [hit,hi]
  simp_rw [he]
  have hm := integrable_finsetSum Finset.univ (fun i _ =>
    (visitWeight_integrable (path i) (q y)).const_mul (hit i))
  rw [integral_sub hm (integrable_const _),count_weighted_mean path hit (hq y),integral_const,
    probReal_univ,one_smul,sub_self]

theorem blockCountError_power_bound {b d m : ℕ} (hb : 0 < b)
    (hm : m = 2 ∨ m = 4) (path : Fin b → Finset (Fin d))
    {q : Reports b → Fin d → ℝ} (mq : ∀ j, Measurable (fun y => q y j))
    (hq : ∀ y j, q y j ∈ Ioc (0:ℝ) 1)
    (hInv : ∀ y i, (visitProbability (path i) (q y))⁻¹ ≤ (b:ℝ)^2)
    {A : Set ℝ} (mA : MeasurableSet A) (y : Reports b)
    (R : Fin b → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hMom : ∀ i, y i ∈ A →
      (∫ u, (visitWeight (path i) (q y) u-1)^m ∂uniformSample d) ≤ R i) :
    let multi := ∃ i j : Fin b, i ≠ j ∧ y i ∈ A ∧ y j ∈ A
    (∫ u, (blockCountError path q A y u)^m ∂uniformSample d) ≤
      (∑ i, if y i ∈ A then R i else 0) + (if multi then (b:ℝ)^12 else 0) := by
  classical
  intro multi
  by_cases hMulti : multi
  · have hB : (1:ℝ) ≤ b := by exact_mod_cast hb
    have he : ∀ u, (blockCountError path q A y u)^m ≤ (b:ℝ)^12 := by
      intro u
      have hh := pow_le_pow_left₀ (abs_nonneg _) (blockCountError_abs_le hb path hq hInv A y u) m
      rcases hm with rfl|rfl
      · rw [sq_abs,← pow_mul] at hh
        exact hh.trans (pow_le_pow_right₀ hB (by decide : 3*2 ≤ 12))
      · rw [show |blockCountError path q A y u|^4 = (blockCountError path q A y u)^4 by
          calc
            _ = (|blockCountError path q A y u|^2)^2 := by ring
            _ = (blockCountError path q A y u)^4 := by rw [sq_abs]; ring,
          ← pow_mul] at hh
        exact hh
    have hm0 : ∀ u, 0 ≤ (blockCountError path q A y u)^m := by
      intro u
      rcases hm with rfl|rfl <;> positivity
    have hi : Integrable (fun u => (blockCountError path q A y u)^m) (uniformSample d) := by
      refine Integrable.of_bound
        ((((blockCountError_meas path mq mA).comp
          (measurable_const.prodMk measurable_id)).pow_const m).aestronglyMeasurable) ((b:ℝ)^12) ?_
      exact ae_of_all _ fun u => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hm0 u)] using he u
    rw [ite_eq_left hMulti]
    have h := integral_mono hi (integrable_const ((b:ℝ)^12)) he
    rw [integral_const,probReal_univ,one_smul] at h
    exact h.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => by split <;> simp [hR])))
  · rw [ite_eq_right hMulti,add_zero]
    by_cases hHit : ∃ i, y i ∈ A
    · obtain ⟨i,hi⟩ := hHit
      have he (u : Reports d) : blockCountError path q A y u = visitWeight (path i) (q y) u-1 := by
        unfold blockCountError
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hj : y j ∉ A := fun hj => hMulti ⟨j,i,hji,hj,hi⟩
          simp [hj]
        · simp
      simp_rw [he]
      exact (hMom i hi).trans (by
        have hsingle := Finset.single_le_sum (f:=fun j => if y j ∈ A then R j else 0)
          (fun j _ => by split <;> simp [hR]) (Finset.mem_univ i)
        simpa only [ite_eq_left hi] using hsingle)
    · have he (u : Reports d) : blockCountError path q A y u = 0 := by
        unfold blockCountError
        exact Finset.sum_eq_zero (fun i _ => by simp [show y i ∉ A from fun h => hHit ⟨i,h⟩])
      have hm0 : m ≠ 0 := by rcases hm with rfl|rfl <;> decide
      simp_rw [he,zero_pow hm0,integral_zero]
      exact Finset.sum_nonneg (fun i _ => by split <;> simp [hR])

end Search
end
end V8.RealModel

