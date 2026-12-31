import V8Math.OrderEvent

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 150000

namespace V8.RealModel
noncomputable section
namespace Search

variable {d : ℕ}

/-- On the full tree the coins for all possible nodes are sampled independently. -/
def visitEvent (path : Finset (Fin d)) (q : Fin d → ℝ) : Set (Reports d) :=
  Set.pi univ (fun j => if j ∈ path then Iio (q j) else univ)

def visitProbability (path : Finset (Fin d)) (q : Fin d → ℝ) : ℝ :=
  ∏ j ∈ path, q j

theorem visitEvent_meas (path : Finset (Fin d)) (q : Fin d → ℝ) :
    MeasurableSet (visitEvent path q) := by
  apply MeasurableSet.pi (countable_univ)
  intro j _
  split
  · exact measurableSet_Iio
  · exact MeasurableSet.univ

theorem visit_probability (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Icc (0:ℝ) 1) :
    (uniformSample d).real (visitEvent path q) = visitProbability path q := by
  have hk (j : Fin d) : uniformCoin.real (if j ∈ path then Iio (q j) else univ) =
      if j ∈ path then q j else 1 := by
    by_cases hj : j ∈ path
    · simpa only [ite_eq_left hj] using Ranks.coin_prob (hq j)
    · simp only [ite_eq_right hj,probReal_univ]
  rw [visitEvent,Measure.real_def,uniformSample,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [← Measure.real_def,hk]
  rw [← Finset.prod_filter]
  simp [visitProbability]

theorem visit_probability_pos (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, 0 < q j) : 0 < visitProbability path q :=
  Finset.prod_pos (fun j _ => hq j)

def visitWeight (path : Finset (Fin d)) (q : Fin d → ℝ) : Reports d → ℝ :=
  (visitEvent path q).indicator (fun _ => (visitProbability path q)⁻¹)

/-- Conditional on the reports and the pilot, each weighted leaf hit is unbiased. -/
theorem visit_weight_mean (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    (∫ u, visitWeight path q u ∂uniformSample d) = 1 := by
  rw [visitWeight,integral_indicator (visitEvent_meas _ _),setIntegral_const,smul_eq_mul,
    visit_probability path (fun j => ⟨(hq j).1.le,(hq j).2⟩),
    mul_inv_cancel₀ (visit_probability_pos path (fun j => (hq j).1)).ne']

theorem visit_event_inter (A B : Finset (Fin d)) (q : Fin d → ℝ) :
    visitEvent A q ∩ visitEvent B q = visitEvent (A ∪ B) q := by
  ext u
  simp only [visitEvent,mem_inter_iff,mem_pi,mem_univ,true_implies]
  constructor
  · intro h j
    by_cases hA : j ∈ A
    · rw [ite_eq_left (Finset.mem_union_left B hA)]
      simpa only [ite_eq_left hA] using h.1 j
    · by_cases hB : j ∈ B
      · rw [ite_eq_left (Finset.mem_union_right A hB)]
        simpa only [ite_eq_left hB] using h.2 j
      · simp [hA,hB]
  · intro h
    constructor
    · intro j
      by_cases hj : j ∈ A
      · rw [ite_eq_left hj]
        simpa only [ite_eq_left (Finset.mem_union_left B hj)] using h j
      · simp [hj]
    · intro j
      by_cases hj : j ∈ B
      · rw [ite_eq_left hj]
        simpa only [ite_eq_left (Finset.mem_union_right A hj)] using h j
      · simp [hj]

/-- The common factors are counted once in the visit event and twice in the weight. -/
theorem visit_weight_pair (A B : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    (∫ u, visitWeight A q u * visitWeight B q u ∂uniformSample d) =
      (visitProbability (A ∩ B) q)⁻¹ := by
  have hp (J : Finset (Fin d)) := (visit_probability_pos J (fun j => (hq j).1)).ne'
  have he : (fun u => visitWeight A q u * visitWeight B q u) =
      (visitEvent (A ∪ B) q).indicator
        (fun _ => (visitProbability A q)⁻¹*(visitProbability B q)⁻¹) := by
    rw [← visit_event_inter]
    funext u
    by_cases hA : u ∈ visitEvent A q <;> by_cases hB : u ∈ visitEvent B q <;>
      simp [visitWeight,hA,hB]
  rw [he,integral_indicator (visitEvent_meas _ _),setIntegral_const,smul_eq_mul,
    visit_probability _ (fun j => ⟨(hq j).1.le,(hq j).2⟩)]
  have hprod : visitProbability (A ∪ B) q * visitProbability (A ∩ B) q =
      visitProbability A q * visitProbability B q := Finset.prod_union_inter
  field_simp [hp]
  exact hprod

theorem visitWeight_integrable (path : Finset (Fin d)) (q : Fin d → ℝ) :
    Integrable (visitWeight path q) (uniformSample d) :=
  (integrable_const _).indicator (visitEvent_meas path q)

/-- The hits are fixed when evaluating the expectation over the independent node coins. -/
theorem count_weighted_mean {m : ℕ} (paths : Fin m → Finset (Fin d))
    (hits : Fin m → ℝ) {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    (∫ u, ∑ i, hits i * visitWeight (paths i) q u ∂uniformSample d) = ∑ i, hits i := by
  rw [integral_finsetSum _ (fun i _ => (visitWeight_integrable (paths i) q).const_mul (hits i))]
  simp only [integral_const_mul,visit_weight_mean _ hq,mul_one]

/-- A list represents a tuple of leaves, with repetitions allowed for moments. -/
def jointPath (paths : List (Finset (Fin d))) : Finset (Fin d) :=
  paths.foldr (· ∪ ·) ∅

private theorem joint_weight_pointwise (paths : List (Finset (Fin d))) (q : Fin d → ℝ)
    (u : Reports d) :
    (paths.map (fun path => visitWeight path q u)).prod =
      (visitEvent (jointPath paths) q).indicator
        (fun _ => (paths.map (fun path => (visitProbability path q)⁻¹)).prod) u := by
  induction paths with
  | nil =>
    simp [jointPath,visitEvent]
  | cons path rest ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [show jointPath (path::rest) = path ∪ jointPath rest from rfl,← visit_event_inter]
    by_cases hA : u ∈ visitEvent path q <;> by_cases hB : u ∈ visitEvent (jointPath rest) q <;>
      simp [visitWeight,hA,hB]

theorem visit_weight_joint (paths : List (Finset (Fin d))) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    (∫ u, (paths.map (fun path => visitWeight path q u)).prod ∂uniformSample d) =
      visitProbability (jointPath paths) q *
        (paths.map (fun path => (visitProbability path q)⁻¹)).prod := by
  simp_rw [joint_weight_pointwise paths q]
  rw [integral_indicator (visitEvent_meas _ _),setIntegral_const,smul_eq_mul,
    visit_probability _ (fun j => ⟨(hq j).1.le,(hq j).2⟩)]

end Search
end
end V8.RealModel

