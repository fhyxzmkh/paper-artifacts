import V8Math.OrderSample

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped Classical

def event (n : ℕ) (s : Set ℕ) (x : ℝ) := {y : Reports n | below y x ∈ s}
def chance (n : ℕ) (s : Set ℕ) (x : ℝ) := (uniformSample n).real (event n s x)

theorem event_meas (n : ℕ) (s : Set ℕ) (x : ℝ) : MeasurableSet (event n s x) :=
  (below_meas (show Measurable (fun y : Reports n => y) from measurable_id)
    (measurable_const (a := x))) ((Set.to_countable s).measurableSet)

theorem chance_range (n : ℕ) (s : Set ℕ) (x : ℝ) : chance n s x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

theorem chance_meas (n : ℕ) (s : Set ℕ) : Measurable (chance n s) := by
  have hm : MeasurableSet {p : ℝ × Reports n | below p.2 p.1 ∈ s} :=
    below_meas measurable_snd measurable_fst ((Set.to_countable s).measurableSet)
  exact (measurable_measure_prodMk_left (ν := uniformSample n) hm).ennreal_toReal

theorem chance_integral (n : ℕ) (s : Set ℕ) (x c : ℝ) :
    (∫ y : Reports n, if below y x ∈ s then c else 0 ∂uniformSample n) = c*chance n s x := by
  change (∫ y, (event n s x).indicator (fun _ => c) y ∂uniformSample n) = _
  rw [integral_indicator (event_meas _ _ _),setIntegral_const,smul_eq_mul,mul_comm,chance]

theorem coin_prob {x : ℝ} (hx : x ∈ Icc 0 1) : uniformCoin.real (Iio x) = x := by
  have h : Iio x ∩ Ico (0:ℝ) 1 = Ico 0 x := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2, h.1,h.2.trans_le hx.2⟩
  rw [Measure.real_def,uniformCoin,Measure.restrict_apply measurableSet_Iio,h,
    Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hx.1]

theorem coin_step {x : ℝ} (hx : x ∈ Icc 0 1) (a b : ℝ) :
    (∫ u, if u < x then a else b ∂uniformCoin) = x*a+(1-x)*b := by
  have h (u : ℝ) : (if u < x then a else b) =
      (Iio x).indicator (fun _ => a-b) u + b := by
    by_cases hu : u < x <;> simp [hu]
  simp_rw [h]
  rw [integral_add ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,coin_prob hx,
    integral_const,probReal_univ,one_smul]
  ring

end Ranks

end
end V8.RealModel
