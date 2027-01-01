import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import RealizedWindow
import ProjectionEnergy
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dropout
set_option maxHeartbeats 2200000
variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {K : ℝ} {F : ℕ} {μ : Measure Ω} {w : PatternLaw μ K F}

/-- The ambient space can include decoder coins, other columns and the
    actual input. The reference tag is F. Other tags are 0,...,F-1. -/
structure LocalDraw (w : PatternLaw μ K F) (U : Type*) [MeasurableSpace U] where
  kernel : Kernel Ω U
  markov : IsMarkovKernel kernel
  ordinary : ∀ x j, RealizedWindow U (w.a x) j
  reference : Ω → Measure U
  refProb : ∀ x, IsProbabilityMeasure (reference x)
  tag : Ω × U → ℕ
  count : Ω × U → ℕ
  mt : Measurable tag
  mn : Measurable count
  refTag : ∀ x, ∀ᵐ u ∂reference x, tag (x,u) = F
  ordTag : ∀ x j, j ∈ range F → ∀ᵐ u ∂(ordinary x j).law,
    tag (x,u) = j ∧ count (x,u) = (ordinary x j).n u
  mix : ∀ x, kernel x = ENNReal.ofReal (1/2) • reference x +
    ∑ j ∈ range F, ENNReal.ofReal (1/(F:ℝ)/2) • (ordinary x j).law

variable (d : LocalDraw w U)
def sampleLaw := μ ⊗ₘ d.kernel
def sampleZ (z : Ω × U) := readoutZ (w.a z.1) F (d.tag z,d.count z)

theorem sample_probability [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sampleLaw d) := by
  let _ := d.markov
  unfold sampleLaw
  infer_instance

theorem sample_measurable : Measurable (sampleZ d) :=
  (projection_measurable w).comp (measurable_fst.prodMk (d.mt.prodMk d.mn))

theorem reference_center (x : Ω) :
    ∀ᵐ u ∂d.reference x, sampleZ d (x,u) = 0 := by
  filter_upwards [d.refTag x] with u hu
  simp [sampleZ,readoutZ,hu]

theorem ordinary_center (x : Ω) (j : ℕ) (hj : j ∈ range F) :
    ∀ᵐ u ∂(d.ordinary x j).law, sampleZ d (x,u) = realizedZ (d.ordinary x j) u := by
  filter_upwards [d.ordTag x j hj] with u hu
  simp [sampleZ,readoutZ,hu.1,hu.2,mem_range.mp hj,realized_lookup]

theorem sample_slice (x : Ω) :
    Integrable (fun u => sampleZ d (x,u)^2) (d.kernel x) ∧
    (∫ u, sampleZ d (x,u)^2 ∂d.kernel x) = sumEnergy (w.a x) F/F/2 := by
  let f := fun u => sampleZ d (x,u)^2
  have hr : f =ᵐ[d.reference x] fun _ => 0 := by
    filter_upwards [reference_center d x] with u hu
    simp [f,hu]
  have ho (j : ℕ) (hj : j ∈ range F) :
      f =ᵐ[(d.ordinary x j).law] fun u => realizedZ (d.ordinary x j) u ^ 2 := by
    filter_upwards [ordinary_center d x j hj] with u hu
    simp [f,hu]
  have ir : Integrable f (ENNReal.ofReal (1/2) • d.reference x) :=
    ((integrable_zero _ _ _).congr hr.symm).smul_measure ENNReal.ofReal_ne_top
  have io (j : ℕ) (hj : j ∈ range F) :
      Integrable f (ENNReal.ofReal (1/(F:ℝ)/2) • (d.ordinary x j).law) :=
    ((realized_integrable _).congr (ho j hj).symm).smul_measure ENNReal.ofReal_ne_top
  have isum := integrable_finsetSum_measure.mpr io
  rw [d.mix x]
  refine ⟨integrable_add_measure.mpr ⟨ir,isum⟩,?_⟩
  rw [integral_add_measure ir isum,integral_finsetSum_measure io,integral_smul_measure,
    integral_congr_ae hr,integral_zero,smul_zero,zero_add]
  unfold sumEnergy
  rw [Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  rw [integral_smul_measure,integral_congr_ae (ho j hj),realized_square,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

theorem sample_integrable [IsProbabilityMeasure μ] :
    Integrable (fun z => sampleZ d z ^ 2) (sampleLaw d) := by
  let _ := d.markov
  apply (Measure.integrable_compProd_iff
    ((sample_measurable d).pow_const 2).aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall (fun x => (sample_slice d x).1),?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),fun x => (sample_slice d x).2]
  exact ((sumEnergy_integrable w).div_const _).div_const _

theorem full_projection [IsProbabilityMeasure μ] :
    (∫ z, sampleZ d z ^ 2 ∂sampleLaw d) =
      ((∫ x, ∑ j ∈ range F, residualMass ((patternBatch w).slice x j) ∂μ)/F)/2 := by
  let _ := d.markov
  unfold sampleLaw
  rw [Measure.integral_compProd (sample_integrable d)]
  simp_rw [fun x => (sample_slice d x).2]
  rw [integral_div,integral_div]
  rfl

theorem full_residual [IsProbabilityMeasure μ] :
    (∫ z, sampleZ d z ^ 2 ∂sampleLaw d) ≤
      3*stepConstant K (K^2) K*K/F := by
  have h := (projected_energy _ _ (patternBatch w)
    (sample_integrable d) (full_projection d)).2
  unfold residualBudget at h
  exact h.trans_eq (by ring)


variable {a : Ordinary K} {j : ℕ}

/-- Disjoint count atoms generate the full count sigma-algebra. -/
theorem count_set_integral (v : RealizedWindow U a j) (s : Set ℕ)
    (f : U → ℝ) (hf : Integrable f v.law) :
    (∫ u in v.n ⁻¹' s, f u ∂v.law) =
      ∑ r ∈ (range (a.xs.length+1)).filter (fun r => r ∈ s),
        ∫ u in {u | v.n u = r}, f u ∂v.law := by
  classical
  let I := (range (a.xs.length+1)).filter (fun r => r ∈ s)
  let A := fun r => {u | v.n u = r}
  have hm (r : ℕ) : MeasurableSet (A r) := v.mn (measurableSet_singleton r)
  have h : (v.n ⁻¹' s).indicator f = fun u => ∑ r ∈ I, (A r).indicator f u := by
    funext u
    by_cases hu : v.n u ∈ s
    · have hmem : v.n u ∈ I :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (v.bound u)),hu⟩
      rw [sum_eq_single_of_mem (v.n u) hmem]
      · simp [A,hu]
      · intro r _ hr
        simp [A,Ne.symm hr]
    · rw [Set.indicator_of_notMem (show u ∉ v.n ⁻¹' s from hu),eq_comm]
      apply sum_eq_zero
      intro r hr
      have hne : v.n u ≠ r := fun he => hu (he.symm ▸ (mem_filter.mp hr).2)
      simp [A,hne]
  rw [← integral_indicator (v.mn (Set.to_countable s).measurableSet),h,
    integral_finsetSum _ (fun r _ => hf.indicator (hm r))]
  apply sum_congr rfl
  intro r _
  exact integral_indicator (hm r)

theorem realized_condExp (v : RealizedWindow U a j) (ht : Integrable v.T v.law) :
    realizedZ v =ᵐ[v.law] v.law[v.T | MeasurableSpace.comap v.n inferInstance] := by
  let _ := v.prob
  have hz : Measurable[MeasurableSpace.comap v.n inferInstance] (realizedZ v) :=
    (measurable_of_countable (f:=countMean v.law v.n v.T)).comp (comap_measurable v.n)
  have hm := measurable_iff_comap_le.mp v.mn
  have hi : Integrable (realizedZ v) v.law := by
    apply ((integrable_const (μ:=v.law) (1:ℝ)).add (realized_integrable v)).mono'
      ((hz.mono hm le_rfl).aestronglyMeasurable)
    filter_upwards with u
    simp only [Real.norm_eq_abs,Pi.add_apply]
    nlinarith [sq_abs (realizedZ v u)]
  apply ae_eq_condExp_of_forall_setIntegral_eq hm ht (fun _ _ _ => hi.integrableOn) _
    hz.aestronglyMeasurable
  intro S hs _
  obtain ⟨s,_,rfl⟩ := hs
  rw [count_set_integral v s _ hi,count_set_integral v s _ ht]
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)
  have hmeas : MeasurableSet {u | v.n u = r} := v.mn (measurableSet_singleton r)
  have he : (∫ u in {u | v.n u = r}, realizedZ v u ∂v.law) =
      ∫ _ in {u | v.n u = r}, projectionAt a j r ∂v.law := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hmeas] with u hu
    rw [realized_lookup,show v.n u = r from hu]
  rw [he,setIntegral_const,smul_eq_mul,realized_mass v r h,realized_signed v r h]
  unfold projectionAt
  by_cases h0 : (atScale a j).π r = 0
  · have hb := (atScale a j).bound r (mem_filter.mp hr).1
    rw [h0,mul_zero,abs_nonpos_iff] at hb
    simp [h0,hb]
  field_simp

theorem sample_condExp (x : Ω) (j : ℕ) (hj : j ∈ range F) :
    (fun u => sampleZ d (x,u)) =ᵐ[(d.ordinary x j).law]
      (d.ordinary x j).law[(d.ordinary x j).T |
        MeasurableSpace.comap (d.ordinary x j).n inferInstance] :=
  by
    filter_upwards [ordinary_center d x j hj,realized_condExp (d.ordinary x j) (realized_test_integrable _)] with u h1 h2
    exact h1.trans h2


theorem explicit_residual [IsProbabilityMeasure μ] (hk : 4 ≤ K) :
    (∫ z, sampleZ d z ^ 2 ∂sampleLaw d) ≤ 12*K^7/F := by
  have hp : 0 < K := by linarith
  have h1 : K*(K^2)^2 ≤ 4*K^2*(K^2)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have h2 : K^2 ≤ 4*K^2*(K^2)^2 := by
    have h := one_le_pow₀ (show 1 ≤ K by linarith) (n:=4)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg K)]
  refine (full_residual d).trans_eq ?_
  rw [stepConstant,max_eq_left h2,max_eq_right h1]
  ring

/-- Transfer to a larger probability space by its observation map.
    These are the integrability and project fields of the local certificate. -/
theorem projection_transfer [IsProbabilityMeasure μ] {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (f : Ξ → Ω × U) (Z : Ξ → ℝ)
    (hf : MeasurePreserving f ν (sampleLaw d)) (hz : Z =ᵐ[ν] sampleZ d ∘ f) :
    Integrable (fun x => Z x ^ 2) ν ∧
    (∫ x, Z x ^ 2 ∂ν) =
      ((∫ x, ∑ j ∈ range F, residualMass ((patternBatch w).slice x j) ∂μ)/F)/2 := by
  have he : (fun x => Z x^2) =ᵐ[ν] (fun x => sampleZ d x ^ 2) ∘ f := by
    filter_upwards [hz] with x hx
    simp [hx]
  have hi := sample_integrable d
  rw [← hf.map_eq] at hi
  refine ⟨((integrable_map_measure hi.aestronglyMeasurable hf.measurable.aemeasurable).mp hi).congr
    he.symm,?_⟩
  rw [integral_congr_ae he,← full_projection d,← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable).symm

end Dropout

#print axioms Dropout.sample_probability
#print axioms Dropout.sample_measurable
#print axioms Dropout.reference_center
#print axioms Dropout.ordinary_center
#print axioms Dropout.sample_slice
#print axioms Dropout.sample_integrable
#print axioms Dropout.full_projection
#print axioms Dropout.full_residual
#print axioms Dropout.count_set_integral
#print axioms Dropout.realized_condExp
#print axioms Dropout.sample_condExp
#print axioms Dropout.explicit_residual
#print axioms Dropout.projection_transfer
