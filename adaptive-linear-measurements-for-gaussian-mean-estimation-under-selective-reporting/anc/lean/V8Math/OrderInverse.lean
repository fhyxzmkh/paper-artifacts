import V8Math.OrderWidthBound
import V8Math.RankEntropy
import V8Math.FullCDF

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped Classical

def complement (u : ℝ) := 1-u
def mirror (y : Reports n) : Reports n := fun i => 1-y i
def inverse (P : Measure ℝ) (u : ℝ) :=
  if u ∈ Ioo (0:ℝ) 1 then Function.invFun (cdf P) u else 0

theorem complement_inside {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 1-u ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hu.2],by linarith [hu.1]⟩

theorem complement_law : MeasurePreserving complement uniformCoin uniformCoin := by
  have he : (fun x : ℝ => 1-x) ⁻¹' Ioc 0 1 = Ico (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  rw [he,← uniform_interval] at h
  exact h

theorem mirror_law (n : ℕ) : MeasurePreserving mirror (uniformSample n) (uniformSample n) :=
  measurePreserving_pi (fun _ => uniformCoin) (fun _ => uniformCoin)
    (f := fun _ => complement) (fun _ => complement_law)

variable {P : Measure ℝ} (hp : FullCDF P)
include hp

theorem inverse_eq {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    cdf P (inverse P u) = u := by
  rw [inverse,ite_eq_left hu]
  exact Function.invFun_eq (hp.exists_inverse hu)

theorem inverse_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    inverse P u ≤ x ↔ u ≤ cdf P x := by
  rw [← hp.strict.le_iff_le,inverse_eq hp hu]

theorem inverse_meas : Measurable (inverse P) := by
  apply measurable_of_Iic
  intro x
  have he : inverse P ⁻¹' Iic x = (Ioo (0:ℝ) 1).ite (Iic (cdf P x))
      ((fun _ : ℝ => (0:ℝ)) ⁻¹' Iic x) := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · simp [Set.ite,h,inverse_le hp h]
    · simp [Set.ite,h,inverse]
  rw [he]
  exact measurableSet_Ioo.ite measurableSet_Iic (measurable_const measurableSet_Iic)

theorem inverse_law : MeasurePreserving (inverse P) uniformCoin P := by
  let _ := hp.prob
  let _ := (Measure.isProbabilityMeasure_map_iff (inverse_meas hp).aemeasurable).mpr
    (show IsProbabilityMeasure uniformCoin by infer_instance)
  refine ⟨inverse_meas hp,Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  have he : inverse P ⁻¹' Iic x =ᵐ[uniformCoin] Iic (cdf P x) := by
    filter_upwards [coin_interior] with y hy
    exact inverse_le hp hy x
  have hn : NullSingletonClass uniformCoin := by unfold uniformCoin; infer_instance
  rw [Measure.map_apply (inverse_meas hp) measurableSet_Iic,measure_congr he,
    ← measure_congr Iio_ae_eq_Iic,← ofReal_cdf]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    (congrArg ENNReal.ofReal (coin_prob (Ioo_subset_Icc_self (hp.inside x))))

end Ranks

end
end V8.RealModel
