import V8Math.ScreenFailuresMgf
import V8Math.ScreenQuota
import V8Math.WorstOpeningFormula
import V8Math.CopyDensity

open MeasureTheory Set Real
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

private theorem opening_event_meas (c : ℝ) : MeasurableSet (WorstOpening.openEvent c) :=
  (WorstOpening.closedEvent_closed c).measurableSet.compl

def openingTally {n : ℕ} (c : ℝ) (x : Fin n → ℝ × ℝ) : ℕ :=
  ∑ i, if x i ∈ WorstOpening.openEvent c then 1 else 0

theorem openingTally_meas (n : ℕ) (c : ℝ) : Measurable (openingTally (n:=n) c) := by
  have hOpen := opening_event_meas c
  unfold openingTally
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) hOpen) measurable_const measurable_const

theorem openingTally_le {n : ℕ} (c : ℝ) (x : Fin n → ℝ × ℝ) : openingTally c x ≤ n := by
  unfold openingTally
  calc
    _ ≤ ∑ _ : Fin n, (1:ℕ) := Finset.sum_le_sum fun i _ => by split <;> simp
    _ = n := by simp

theorem openingPower_integrable {P : Measure ℝ} [IsProbabilityMeasure P] {t : ℝ} (ht : 1 ≤ t)
    (n : ℕ) (c : ℝ) :
    Integrable (fun x : Fin n → ℝ × ℝ => t^openingTally c x) (Measure.pi fun _ => P.prod P) := by
  apply Integrable.of_bound ((Measurable.of_discrete : Measurable (fun j : ℕ => t^j)).comp (openingTally_meas n c)).aestronglyMeasurable (t^n)
  exact ae_of_all _ fun x => by
    change ‖t^openingTally c x‖ ≤ t^n
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
    exact pow_le_pow_right₀ ht (openingTally_le c x)

theorem openingMoment (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) (c t : ℝ) :
    (∫ x : Fin n → ℝ × ℝ, t^openingTally c x ∂Measure.pi (fun _ => P.prod P)) =
      (1-WorstOpening.openingProbability c P+WorstOpening.openingProbability c P*t)^n := by
  let E := WorstOpening.openEvent c
  have hE : MeasurableSet E := opening_event_meas c
  let f := E.indicator (fun _ => t-1)
  have hF : ∀ x : Fin n → ℝ × ℝ, t^openingTally c x = ∏ i, (f (x i)+1) := by
    intro x
    rw [openingTally,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : x j ∈ E
    · simp only [show x j ∈ WorstOpening.openEvent c from hj,ite_true,pow_one,f,indicator_of_mem hj,
        sub_add_cancel]
    · simp only [show x j ∉ WorstOpening.openEvent c from hj,ite_false,pow_zero,f,indicator_of_notMem hj,
        zero_add]
  simp_rw [hF]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun z => f z+1)]
  have hI : (∫ z, (f z+1) ∂(P.prod P)) =
      1-WorstOpening.openingProbability c P+WorstOpening.openingProbability c P*t := by
    rw [integral_add ((integrable_const _).indicator hE) (integrable_const _)]
    rw [integral_indicator hE,setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul,probReal_univ,one_mul]
    unfold WorstOpening.openingProbability
    ring
  simp only [hI,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem opening_budget_probability_of_gate {P : Measure ℝ} [IsProbabilityMeasure P]
    {n m l k r : ℕ} {p t c α : ℝ} (ht : 1 ≤ t) (hα : α ∈ Icc 0 1)
    (hp : WorstOpening.openingProbability c P ≤ p) (hden : 0 < 1-(1-α)*t^(r-1)) :
    ((Measure.pi (fun _ : Fin n => P.prod P)).prod (uniformSample l)).real
      {z | m-n < openingTally c z.1+(r-1)*failuresBefore α (2*k) z.2} ≤
      (1-p+p*t)^n/t^(m-n)*(α/(1-(1-α)*t^(r-1)))^(2*k) := by
  let A : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => P.prod P)
  let Z := fun z : (Fin n → ℝ × ℝ) × Reports l =>
    t^(openingTally c z.1+(r-1)*failuresBefore α (2*k) z.2)
  have hT : 1 ≤ t^(r-1) := one_le_pow₀ ht
  have hI₁ := openingPower_integrable (P:=P) ht n c
  have hI₂ := failurePower_integrable (α:=α) hT l (2*k)
  have hZ : Z = fun z => t^openingTally c z.1*(t^(r-1))^failuresBefore α (2*k) z.2 := by
    funext z
    simp only [Z,pow_add,pow_mul]
  have hi : Integrable Z (A.prod (uniformSample l)) := by
    rw [hZ]
    exact hI₁.mul_prod hI₂
  have hI : (∫ z, Z z ∂A.prod (uniformSample l)) =
    (1-WorstOpening.openingProbability c P+WorstOpening.openingProbability c P*t)^n *
      failureMoment α (t^(r-1)) l (2*k) := by
    rw [hZ]
    dsimp only
    rw [integral_prod_mul (fun a : Fin n → ℝ × ℝ => t^openingTally c a)
      (fun u : Reports l => (t^(r-1))^failuresBefore α (2*k) u),openingMoment,failureMoment]
  have hC : {z : (Fin n → ℝ × ℝ) × Reports l |
      m-n < openingTally c z.1+(r-1)*failuresBefore α (2*k) z.2} ⊆
      {z | t^(m-n) ≤ Z z} := by
    intro z hz
    exact pow_le_pow_right₀ ht (le_of_lt hz)
  have ht' : 0 < t^(m-n) := by positivity
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z => show 0 ≤ Z z by dsimp [Z]; exact pow_nonneg (zero_le_one.trans ht) _) hi (t^(m-n))
  have hmon := measureReal_mono (μ:=A.prod (uniformSample l)) hC
  apply hmon.trans
  have hTop : 0 ≤ 1-WorstOpening.openingProbability c P+WorstOpening.openingProbability c P*t := by
    have h1 : WorstOpening.openingProbability c P ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ WorstOpening.openingProbability c P := measureReal_nonneg
    exact add_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 (zero_le_one.trans ht))
  have hp' : 1-WorstOpening.openingProbability c P+WorstOpening.openingProbability c P*t ≤
      1-p+p*t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht)]
  have hE := failureMoment_le (α:=α) hα hT hden l (2*k)
  have hP := mul_le_mul (pow_le_pow_left₀ hTop hp' n) hE
    (integral_nonneg fun _ => by positivity) (pow_nonneg (hTop.trans hp') n)
  have hM := (le_div_iff₀ ht').2 (by simpa only [mul_comm (t^(m-n))] using hMarkov)
  rw [hI] at hM
  refine hM.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hP ht'.le

theorem opening_budget_probability {P : Measure ℝ} [IsProbabilityMeasure P]
    {n m l k r : ℕ} {p t c : ℝ} (ht : 1 ≤ t)
    (hp : WorstOpening.openingProbability c P ≤ p) (hden : 0 < 25-2*t^(r-1)) :
    ((Measure.pi (fun _ : Fin n => P.prod P)).prod (uniformSample l)).real
      {z | m-n < openingTally c z.1+(r-1)*failuresBefore (23/25) (2*k) z.2} ≤
      (1-p+p*t)^n/t^(m-n)*((23:ℝ)/(25-2*t^(r-1)))^(2*k) := by
  have hd : 0 < 1-(1-(23:ℝ)/25)*t^(r-1) := by linarith only [hden]
  have h := opening_budget_probability_of_gate (n:=n) (m:=m) (l:=l) (k:=k)
    ht (α:=23/25) (by norm_num) hp hd
  rw [show ((23:ℝ)/25)/(1-(1-23/25)*t^(r-1)) = 23/(25-2*t^(r-1)) by
    apply (div_eq_div_iff hd.ne' hden.ne').2
    ring] at h
  exact h

end ScreenGrid
end
end V8.RealModel
