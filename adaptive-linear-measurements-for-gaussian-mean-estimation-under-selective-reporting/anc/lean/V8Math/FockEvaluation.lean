import V8Math.FockIsometry

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology ComplexConjugate

/-- Pointwise continuous evaluations agree with the Hilbert-space
    isometry almost everywhere, by a subsequence in the target. -/
theorem evaluation_of_total {E X I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [MeasurableSpace X] {P : Measure X} {u : I → E}
    (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (U : E →ₗᵢ[ℂ] Lp ℂ 2 P) (K : X → E)
    (h : ∀ i, (fun z => U (u i) z) =ᵐ[P] fun z => inner ℂ (K z) (u i)) (f : E) :
    (fun z => U f z) =ᵐ[P] fun z => inner ℂ (K z) f := by
  have hs (g : E) (hg : g ∈ Submodule.span ℂ (Set.range u)) :
      (fun z => U g z) =ᵐ[P] fun z => inner ℂ (K z) g := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact h i
    | zero =>
      simp only [map_zero,inner_zero_right]
      exact Lp.coeFn_zero _ _ _
    | add g v _ _ hg hv =>
      rw [map_add]
      filter_upwards [Lp.coeFn_add (U g) (U v),hg,hv] with z hz h1 h2
      simp only [hz,Pi.add_apply,h1,h2,inner_add_right]
    | smul c g _ hg =>
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (U g),hg] with z hz h1
      simp only [hz,Pi.smul_apply,h1,inner_smul_right,smul_eq_mul]
  have hcl : f ∈ closure (Submodule.span ℂ (Set.range u) : Set E) := by
    rw [← Submodule.topologicalClosure_coe,hu]
    exact trivial
  obtain ⟨s,hmem,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have ht : Tendsto (fun n => U (s n)) atTop (𝓝 (U f)) := (U.continuous.tendsto f).comp hlim
  obtain ⟨ns,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr (fun n => hs (s n) (hmem n))] with z hz he
  have h' : Tendsto (fun j => inner ℂ (K z) (s (ns j))) atTop (𝓝 (inner ℂ (K z) f)) :=
    tendsto_const_nhds.inner (hlim.comp hm.tendsto_atTop)
  exact tendsto_nhds_unique hz (h'.congr (fun j => (he (ns j)).symm))

variable {ι : Type} [Fintype ι]

def fockEvaluation (f : ComplexL2 ι) (z : ι → ℂ) :=
  inner ℂ (complexVector (fun i => conj (z i))) f

theorem fockEvaluation_tilt (w : ι → ℝ) (z : ι → ℂ) :
    fockEvaluation (complexRowTilt w) z = planeExponential w z := by
  rw [fockEvaluation,complexRowTilt,complexVector_inner]
  simp only [starRingEnd_self_apply,planeExponential,mul_comm]

theorem fockEvaluation_ae (f : ComplexL2 ι) :
    (fun z => fockIsometry ι f z) =ᵐ[complexRows ι] fockEvaluation f := by
  apply evaluation_of_total (complexRowTilt_span ι) (fockIsometry ι)
    (fun z => complexVector (fun i => conj (z i))) _ f
  intro t
  change (fun z => fockIsometry ι (complexRowTilt t) z) =ᵐ[complexRows ι]
    fun z => fockEvaluation (complexRowTilt t) z
  simp_rw [fockIsometry_tilt,fockEvaluation_tilt]
  exact (planeExponential_lp t).coeFn_toLp

theorem fockEvaluation_integral (f : ComplexL2 ι) (z : ι → ℂ) :
    fockEvaluation f z = ∫ y, f y*shiftProduct z y ∂gaussianRows ι := by
  rw [fockEvaluation,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(shiftProduct_lp (fun i => conj (z i))).coeFn_toLp] with y hy
  simp only [RCLike.inner_apply,complexVector,hy,shiftProduct,map_prod,complexShift_conj,
    starRingEnd_self_apply]

end
end V8.RealModel
