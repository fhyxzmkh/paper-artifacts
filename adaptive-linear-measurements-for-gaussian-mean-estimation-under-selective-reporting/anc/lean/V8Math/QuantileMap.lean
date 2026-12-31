import V8Math.FullCDF

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def transportMap (P R : Measure ℝ) (x : ℝ) := Function.invFun (cdf R) (cdf P x)

namespace FullCDF

variable {P R : Measure ℝ}

theorem value (hp : FullCDF P) (hr : FullCDF R) (x : ℝ) :
    cdf R (transportMap P R x) = cdf P x := Function.invFun_eq (hr.exists_inverse (hp.inside x))

theorem invert (hp : FullCDF P) (hr : FullCDF R) :
    Function.LeftInverse (transportMap R P) (transportMap P R) := by
  intro x
  apply hp.strict.injective
  rw [hr.value hp,hp.value hr]

theorem increasing (hp : FullCDF P) (hr : FullCDF R) : StrictMono (transportMap P R) := by
  intro x y h
  rw [← hr.strict.lt_iff_lt,hp.value hr,hp.value hr]
  exact hp.strict h

theorem preimage (hp : FullCDF P) (hr : FullCDF R) (x : ℝ) :
    transportMap P R ⁻¹' Iic x = Iic (transportMap R P x) := by
  ext y
  rw [mem_preimage,mem_Iic,mem_Iic,← hr.strict.le_iff_le,hp.value hr,
    ← hp.strict.le_iff_le (a := y) (b := transportMap R P x),hr.value hp]

theorem preserving (hp : FullCDF P) (hr : FullCDF R) :
    MeasurePreserving (transportMap P R) P R := by
  let _ := hp.prob
  let _ := hr.prob
  have hm := (hp.increasing hr).monotone.measurable
  let _ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp.prob
  refine ⟨hm,Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  rw [Measure.map_apply hm measurableSet_Iic,hp.preimage hr,← ofReal_cdf,hr.value hp,ofReal_cdf]

theorem tail_match (hp : FullCDF P) (hr : FullCDF R) (x : ℝ) :
    R.real (Ioi (transportMap P R x)) = P.real (Ioi x) := by
  rw [hr.tail,hp.tail,hp.value hr]

theorem continuous_map (hp : FullCDF P) (hr : FullCDF R) : Continuous (transportMap P R) :=
  (hp.increasing hr).monotone.continuous_of_surjective (hr.invert hp).surjective

theorem moment (hp : FullCDF P) (hr : FullCDF R) (n : ℕ) :
    (∫ x, (transportMap P R x)^n ∂P) = ∫ y, y^n ∂R := by
  have hm : Measurable (fun y : ℝ => y^n) := by fun_prop
  have hh := hp.preserving hr
  have ht := integral_map hh.aemeasurable hm.aestronglyMeasurable
  rwa [hh.map_eq,eq_comm] at ht

end FullCDF

end
end V8.RealModel
