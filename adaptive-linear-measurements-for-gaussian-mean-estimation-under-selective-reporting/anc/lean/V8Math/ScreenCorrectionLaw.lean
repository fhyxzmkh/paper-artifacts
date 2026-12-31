import V8Math.ScreenGridCountLaw
import V8Math.OrderInverse
import V8Math.ScreenScan
import V8Math.ScreenRetention

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem below_statistic_integral (n : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) (d : ℕ → ℝ) :
    (∫ y : Reports n, d (Ranks.below y u) ∂uniformSample n) =
      ∑ i ∈ Finset.range (n+1), d i*Ranks.binWeight n i u := by
  let g := fun i : ℕ => (Ranks.event n {i} u).indicator (fun _ : Reports n => d i)
  have he (y : Reports n) : d (Ranks.below y u) = ∑ i ∈ Finset.range (n+1), g i y := by
    let b := Ranks.below y u
    have hB : b ≤ n := by
      calc
        b ≤ ∑ _i : Fin n, (1:ℕ) := by
          unfold b Ranks.below
          apply Finset.sum_le_sum
          intro i _
          split <;> decide
        _ = n := by simp
    have hb : b ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hB)
    rw [Finset.sum_eq_single_of_mem b hb]
    · simp [g,b,Ranks.event]
    intro i _ hi
    simp [g,b,Ranks.event,Ne.symm hi]
  have hgi (i : ℕ) : Integrable (g i) (uniformSample n) :=
    (integrable_const (μ:=uniformSample n) (d i)).indicator (Ranks.event_meas n {i} u)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hgi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show g i = (Ranks.event n {i} u).indicator (fun _ : Reports n => d i) from rfl,
    integral_indicator (Ranks.event_meas _ _ _),setIntegral_const,smul_eq_mul,mul_comm]
  change _ * Ranks.chance n {i} u = _
  rw [Ranks.chance_eq hu]

theorem below_P_integral {P : Measure ℝ} (hP : FullCDF P) (n : ℕ) (t : ℝ) (d : ℕ → ℝ) :
    (∫ y : Reports n, d (Ranks.below y t) ∂copies P n) =
      ∑ i ∈ Finset.range (n+1), d i*Ranks.binWeight n i (cdf P t) := by
  have hp : IsProbabilityMeasure P := hP.prob
  let f (u : Reports n) (i : Fin n) := Ranks.inverse P (u i)
  have hm : MeasurePreserving f (uniformSample n) (copies P n) :=
    measurePreserving_pi (fun _ => uniformCoin) (fun _ => P) (f := fun _ => Ranks.inverse P)
      (fun _ => Ranks.inverse_law hP)
  have hd : Measurable (fun y : Reports n => d (Ranks.below y t)) :=
    (measurable_of_countable d).comp (Ranks.below_meas measurable_id measurable_const)
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hd.aestronglyMeasurable]
  calc
    _ = ∫ u : Reports n, d (Ranks.below u (cdf P t)) ∂uniformSample n := by
      apply integral_congr_ae
      filter_upwards [Ranks.sample_interior n] with u hu
      congr 1
      unfold Ranks.below
      apply Finset.sum_congr rfl
      intro i _
      have he : f u i < t ↔ u i < cdf P t := by
        rw [← hP.strict.lt_iff_lt,Ranks.inverse_eq hP (hu i)]
      simp only [he]
    _ = _ := below_statistic_integral n (Ioo_subset_Icc_self (hP.inside t)) d

theorem screen_gate_and_partner {P : Measure ℝ} (hP : FullCDF P)
    (n : ℕ) (α t : ℝ) (hα : 0 ≤ α) :
    cdf P t * (∫ y : Reports n,
      ScreenReadPlan.screenGate (n+1) α (Ranks.below y t) ∂copies P n) =
      screenRetention (n+1) α (cdf P t) := by
  rw [below_P_integral hP]
  have he (i : ℕ) : ScreenReadPlan.screenGate (n+1) α i*Ranks.binWeight n i (cdf P t) =
      screenBinomialWeight n i (cdf P t)*min 1 (α*((n:ℝ)+1)/((i:ℝ)+1)) := by
    simp only [ScreenReadPlan.screenGate,Ranks.binWeight,screenBinomialWeight,Nat.cast_add,Nat.cast_one]
    rw [add_comm (1:ℝ),mul_comm]
  simp_rw [he]
  exact screen_retention_eq n α (cdf P t) hα

end ScreenGrid
end
end V8.RealModel