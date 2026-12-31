import V8Math.TreeBlockMoment
import V8Math.TreeLeafMoment

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section
namespace Search

attribute [local instance] Classical.propDecidable

theorem blockCountError_global_moment {b d k m : ℕ} (hb : 0 < b)
    (hm : m = 2 ∨ m = 4) (path : Fin b → Finset (Fin d))
    {q : Reports b → Fin d → ℝ} (mq : ∀ j, Measurable (fun y => q y j))
    (hq : ∀ y j, q y j ∈ Ioc (0:ℝ) 1)
    (hInv : ∀ y i, (visitProbability (path i) (q y))⁻¹ ≤ (b:ℝ)^2)
    {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ} (mA : MeasurableSet A)
    {fail : Fin b → Fin k → Set (Reports b)} (mf : ∀ i j, MeasurableSet (fail i j))
    {penalty hazard : Fin k → ℝ} (hpen : ∀ j, 0 ≤ penalty j)
    (hProb : ∀ i j, (copies P b).real (((fun y : Reports b => y i) ⁻¹' A) ∩ fail i j) ≤
      P.real A * hazard j)
    (hMom : ∀ y : Reports b, ∀ i, y i ∈ A →
      (∫ u, (visitWeight (path i) (q y) u-1)^m ∂uniformSample d) ≤
        ∑ j, if y ∈ fail i j then penalty j else 0) :
    let Z := fun z : Reports b × Reports d => blockCountError path q A z.1 z.2
    let hitMean := (b:ℝ)*P.real A
    Integrable (fun z => (Z z)^m) ((copies P b).prod (uniformSample d)) ∧
      (∫ z, (Z z)^m ∂(copies P b).prod (uniformSample d)) ≤
        hitMean*(∑ j, penalty j * hazard j)+(b:ℝ)^12*((b:ℝ)^2*(P.real A)^2) := by
  intro Z hitMean
  let H := fun i : Fin b => (fun y : Reports b => y i) ⁻¹' A
  let M := {y : Reports b | ∃ i j : Fin b, i ≠ j ∧ y i ∈ A ∧ y j ∈ A}
  let hCost := fun i j => (H i ∩ fail i j).indicator (fun _ => penalty j)
  have mH (i : Fin b) : MeasurableSet (H i) := (measurable_pi_apply i) mA
  have mM : MeasurableSet M := by
    classical
    have he : M = ⋃ i : Fin b, ⋃ j : Fin b, if i = j then ∅ else H i ∩ H j := by
      ext y
      simp only [M,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨i,j,hij,hi,hj⟩
        exact ⟨i,j,by simpa only [ite_eq_right hij] using (show y ∈ H i ∩ H j from ⟨hi,hj⟩)⟩
      · rintro ⟨i,j,h⟩
        by_cases hij : i = j
        · simp [hij] at h
        · rw [ite_eq_right hij] at h
          exact ⟨i,j,hij,h.1,h.2⟩
    rw [he]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => by
      split
      · exact MeasurableSet.empty
      · exact (mH i).inter (mH j)))
  have hBound (z : Reports b × Reports d) : |Z z| ≤ (b:ℝ)^3 := by
    have h := count_error_abs_le path (hq z.1) z.2 (fun i => decide (z.1 i ∈ A))
      (show 1 ≤ (b:ℝ) by exact_mod_cast hb) (hInv z.1)
    simpa [Z,blockCountError,pow_succ,mul_comm] using h
  have hInt : Integrable (fun z => (Z z)^m) ((copies P b).prod (uniformSample d)) := by
    apply Integrable.of_bound ((blockCountError_meas path mq mA).pow_const m).aestronglyMeasurable
      (((b:ℝ)^3)^m)
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound z) m)
  refine ⟨hInt,?_⟩
  rw [integral_prod _ hInt]
  have hR (y : Reports b) (i : Fin b) : 0 ≤ ∑ j, if y ∈ fail i j then penalty j else 0 := by
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [hpen])
  have hy (y : Reports b) :
      (∫ u, (Z (y,u))^m ∂uniformSample d) ≤
        (∑ i, ∑ j, hCost i j y) + M.indicator (fun _ => (b:ℝ)^12) y := by
    have hh := blockCountError_power_bound hb hm path mq hq hInv mA y
      (fun i => ∑ j, if y ∈ fail i j then penalty j else 0) (hR y) (hMom y)
    have he (i : Fin b) : (if y i ∈ A then (∑ j, if y ∈ fail i j then penalty j else 0) else 0) =
        ∑ j, hCost i j y := by
      by_cases hi : y i ∈ A
      · rw [ite_eq_left hi]
        apply Finset.sum_congr rfl
        intro j _
        simp [hCost,H,hi,indicator_apply]
      · simp [hCost,H,hi]
    simpa only [he,M,indicator_apply,Z,mem_ofPred_eq] using hh
  have hi (i : Fin b) (j : Fin k) : Integrable (hCost i j) (copies P b) :=
    (integrable_const _).indicator ((mH i).inter (mf i j))
  have ih₁ := integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))
  have ih₂ : Integrable (M.indicator (fun _ => (b:ℝ)^12)) (copies P b) :=
    (integrable_const _).indicator mM
  apply (integral_mono hInt.integral_prod_left (ih₁.add ih₂) hy).trans
  simp only [Pi.add_apply]
  rw [integral_add ih₁ ih₂,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  have h1 : (∑ i, ∫ y, ∑ j, hCost i j y ∂copies P b) ≤ hitMean*(∑ j, penalty j*hazard j) := by
    have he (i : Fin b) : (∫ y, ∑ j, hCost i j y ∂copies P b) =
        ∑ j, ∫ y, hCost i j y ∂copies P b := integral_finsetSum _ (fun j _ => hi i j)
    simp_rw [he]
    have hh (i : Fin b) (j : Fin k) :
        (∫ y, hCost i j y ∂copies P b) ≤ P.real A*(penalty j*hazard j) := by
      dsimp only [hCost]
      rw [integral_indicator ((mH i).inter (mf i j)),setIntegral_const,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hProb i j) (hpen j)).trans_eq (by ring)
    calc
      _ ≤ ∑ _i : Fin b, ∑ j, P.real A*(penalty j*hazard j) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hh i j))
      _ = _ := by
        simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,hitMean]
        ring
  have h2 : (∫ y, M.indicator (fun _ => (b:ℝ)^12) y ∂copies P b) ≤
      (b:ℝ)^12*((b:ℝ)^2*(P.real A)^2) := by
    rw [integral_indicator mM,setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [M,copies,listLaw,Fintype.card_fin] using multiple_hit_mass (I:=Fin b) (P:=P) mA)
      (by positivity)
  exact add_le_add h1 h2

theorem blockCountError_global_mean {b d : ℕ} (hb : 0 < b)
    (path : Fin b → Finset (Fin d)) {q : Reports b → Fin d → ℝ}
    (mq : ∀ j, Measurable (fun y => q y j))
    (hq : ∀ y j, q y j ∈ Ioc (0:ℝ) 1)
    (hInv : ∀ y i, (visitProbability (path i) (q y))⁻¹ ≤ (b:ℝ)^2)
    {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ} (mA : MeasurableSet A) :
    (∫ z : Reports b × Reports d, blockCountError path q A z.1 z.2
      ∂(copies P b).prod (uniformSample d)) = 0 := by
  let Z := fun z : Reports b × Reports d => blockCountError path q A z.1 z.2
  have hi : Integrable Z ((copies P b).prod (uniformSample d)) := by
    apply Integrable.of_bound (blockCountError_meas path mq mA).aestronglyMeasurable ((b:ℝ)^3)
    exact ae_of_all _ (fun z => by
      have h := count_error_abs_le path (hq z.1) z.2 (fun i => decide (z.1 i ∈ A))
        (show 1 ≤ (b:ℝ) by exact_mod_cast hb) (hInv z.1)
      simpa [Real.norm_eq_abs,Z,blockCountError,pow_succ,mul_comm] using h)
  rw [integral_prod _ hi]
  simp_rw [Z,blockCountError_mean path hq A,integral_zero]

end Search
end
end V8.RealModel

