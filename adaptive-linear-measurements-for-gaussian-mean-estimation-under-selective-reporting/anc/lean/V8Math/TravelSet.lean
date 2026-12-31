import V8Math.QuantileMap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def travel (T : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 ≤ p.2 ∧ p.2 < T p.1) ∨ (T p.1 ≤ p.2 ∧ p.2 < p.1)}

def travelAt (T : ℝ → ℝ) (t : ℝ) := {x : ℝ | (x,t) ∈ travel T}

def travelCost (T : ℝ → ℝ) (p : ℝ × ℝ) :=
  (travel T).indicator (fun z => |T z.2-z.2|) p

variable {T : ℝ → ℝ}

theorem travel_meas (ht : Measurable T) : MeasurableSet (travel T) :=
  ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd (ht.comp measurable_fst))).union
    ((measurableSet_le (ht.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))

theorem travelAt_meas (ht : Measurable T) (t : ℝ) : MeasurableSet (travelAt T t) :=
  (measurable_id'.prodMk measurable_const) (travel_meas ht)

theorem travelCost_meas (ht : Measurable T) : Measurable (travelCost T) :=
  ((continuous_id.abs.measurable).comp ((ht.comp measurable_snd).sub measurable_snd)).indicator (travel_meas ht)

theorem travelCost_nonneg (T : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ travelCost T p := by
  by_cases h : p ∈ travel T <;> simp [travelCost,h]

theorem travelAt_diff {t y : ℝ} (he : T ⁻¹' Iic t = Iic y) :
    travelAt T t = (Iic t \ Iic y) ∪ (Iic y \ Iic t) := by
  rw [← he]
  ext x
  simp [travelAt,travel,not_le]

variable {P R : Measure ℝ}

theorem travelAt_mass (hp : FullCDF P) (hr : FullCDF R) (t : ℝ) :
    P.real (travelAt (transportMap P R) t) = |cdf P t-cdf R t| := by
  let _ := hp.prob
  let y := transportMap R P t
  have h : cdf P y = cdf R t := hr.value hp _
  rw [travelAt_diff (hp.preimage hr t),← h]
  change P.real ((Iic t \ Iic y) ∪ (Iic y \ Iic t)) = _
  rcases le_total t y with ht|ht
  · rw [sdiff_eq_empty.mpr (Iic_subset_Iic.mpr ht),empty_union,
      measureReal_sdiff (Iic_subset_Iic.mpr ht) measurableSet_Iic,
      abs_of_nonpos (sub_nonpos.mpr (hp.strict.monotone ht)),neg_sub,cdf_eq_real,cdf_eq_real]
  · rw [sdiff_eq_empty.mpr (Iic_subset_Iic.mpr ht),union_empty,
      measureReal_sdiff (Iic_subset_Iic.mpr ht) measurableSet_Iic,
      abs_of_nonneg (sub_nonneg.mpr (hp.strict.monotone ht)),cdf_eq_real,cdf_eq_real]

theorem travel_vertical (hp : FullCDF P) (hr : FullCDF R) (t : ℝ) :
    Integrable (fun x => travelCost (transportMap P R) (x,t)) P ∧
    (∫ x, travelCost (transportMap P R) (x,t) ∂P) =
      |cdf P t-cdf R t| * |transportMap P R t-t| := by
  let _ := hp.prob
  let S := travelAt (transportMap P R) t
  have hm := travelAt_meas (hp.preserving hr).measurable t
  have he : (fun x => travelCost (transportMap P R) (x,t)) =
      S.indicator (fun _ => |transportMap P R t-t|) := by
    funext x
    by_cases h : (x,t) ∈ travel (transportMap P R) <;> simp [S,travelCost,travelAt,indicator,h]
  rw [he]
  refine ⟨(integrable_const _).indicator hm,?_⟩
  rw [integral_indicator_const _ hm,travelAt_mass hp hr,smul_eq_mul]

end
end V8.RealModel
